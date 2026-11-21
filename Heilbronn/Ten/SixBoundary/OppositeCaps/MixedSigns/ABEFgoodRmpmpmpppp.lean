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

/-! The scalar contradiction of the AB/EF route Rmpmpmpppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpppp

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) true] ++ base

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨279, false, (643121/1000000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨125, false, (399574441621/500000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨15, false, (2009258441/3125000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨13, false, (2009258441/3125000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19651852319/50000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (210503/1000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (172143193987/1000000000000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4659113629/12500000000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25169419/64000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (340048087353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((340048087353/500000000000))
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
    cap_seed hs (3,5,9) true (735953/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((735953/1000000))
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
    cap_seed hs (2,7,9) true (643121/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((643121/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (5124759929/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((5124759929/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (399574441621/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((399574441621/500000000000))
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
    cap_seed hs (0,5,1) true (2009258441/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2009258441/3125000000))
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
    cap_seed hs (0,2,4) true (124347819271/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((124347819271/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (19651852319/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-19651852319/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,8) true (210503/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-210503/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4659113629/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4659113629/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (564371/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-564371/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (-1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (1,[137, 246]), (-1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(-1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (-1,[169, 357]), (1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 8 0 2 3 7
def clause : Clause := [[(-1,[23, 678]), (-1,[237, 68]), (1,[37, 268]), (-1,[27, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (1,[279]), (-1,[259]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportQuad (4,5,9,1) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (7,9,1,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (8,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (1,[356, 157]), (-1,[357, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(1,[47, 157]), (-1,[57, 147]), (-1,[17, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [[(-1,[156, 479]), (-1,[169, 457]), (1,[569, 147]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 5 7 4 1 6 9
def clause : Clause := [[(-1,[146, 579]), (-1,[169, 457]), (1,[469, 157]), (-1,[149, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 5 7 1 6 8 9
def clause : Clause := [[(-1,[168, 579]), (1,[689, 157]), (-1,[189, 567]), (-1,[169, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 6 8 4 5 7 9
def clause : Clause := [[(-1,[457, 689]), (-1,[579, 468]), (-1,[479, 568]), (1,[459, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (1,[145, 79]), (-1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (1,[79]), (-1,[59]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (4,5,6,7)
def clause : Clause := [[(1,[456]), (-1,[467]), (-1,[457]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(1,[147]), (-1,[479]), (-1,[149]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C106

namespace C107
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [[(1,[35, 468]), (-1,[356, 48]), (-1,[56, 348]), (-1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 9 3 5 6 7
def clause : Clause := [[(-1,[356, 479]), (-1,[567, 349]), (1,[367, 459]), (-1,[357, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C133

namespace C134
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C134

namespace C135
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨4,5,1,6,9⟩
def clause : Clause := [[(1,[145, 469]), (-1,[456, 149]), (-1,[459, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨4,5,6,7,9⟩
def clause : Clause := [[(-1,[456, 479]), (-1,[457, 469]), (1,[459, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨5,3,4,6,8⟩
def clause : Clause := [[(1,[345, 568]), (-1,[356, 458]), (-1,[358, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 0 1 3 5 6 7
def clause : Clause := [[(1,[356, 17]), (-1,[567, 13]), (-1,[367, 15]), (-1,[357, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 0 6 4 5 7 9
def clause : Clause := [[(-1,[457, 69]), (-1,[579, 46]), (-1,[479, 56]), (1,[459, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 6 7 3 4 5 8
def clause : Clause := [[(1,[345, 678]), (-1,[458, 367]), (-1,[358, 467]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(-1,[156]), (-1,[567]), (1,[157]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,5,9,1) [7] true 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,9,1,6,3) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C134.terms (by
      have h := p.upper_area.2
      norm_num [C134.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 75, 47], ⟨37, false, (168601/250000)⟩⟩, ⟨.polynomial 1, [7, 48, 33], ⟨137, false, (168601/250000)⟩⟩, ⟨.polynomial 2, [5, 42, 34], ⟨147, false, (249629/1000000)⟩⟩, ⟨.polynomial 2, [6, 43, 40], ⟨157, false, (249629/1000000)⟩⟩, ⟨.polynomial 3, [5, 44, 37], ⟨579, false, (8587/50000)⟩⟩, ⟨.polynomial 4, [94, 79, 93, 85, 27], ⟨28, true, (10517/100000)⟩⟩, ⟨.polynomial 5, [89, 76, 88, 79, 26], ⟨15, true, (55349/500000)⟩⟩, ⟨.polynomial 6, [85, 75, 84, 81, 25], ⟨56, true, (135827/1000000)⟩⟩]
def state0 : List Endpoint := [⟨56, true, (135827/1000000)⟩, ⟨15, true, (55349/500000)⟩, ⟨28, true, (10517/100000)⟩, ⟨579, false, (8587/50000)⟩, ⟨157, false, (249629/1000000)⟩, ⟨147, false, (249629/1000000)⟩, ⟨137, false, (168601/250000)⟩, ⟨37, false, (168601/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [97, 54, 91, 71, 22], ⟨38, true, (1989/20000)⟩⟩, ⟨.polynomial 8, [74, 59, 72, 61, 24], ⟨138, true, (134467/1000000)⟩⟩, ⟨.polynomial 9, [72, 45, 71, 48, 13], ⟨249, true, (84203/200000)⟩⟩, ⟨.polynomial 10, [64, 48, 63, 51, 14], ⟨347, true, (30057/200000)⟩⟩, ⟨.polynomial 11, [51, 47, 50, 48, 15], ⟨489, true, (154671/1000000)⟩⟩, ⟨.polynomial 12, [101, 60, 96, 71, 27], ⟨57, true, (61477/500000)⟩⟩, ⟨.polynomial 13, [97, 52, 87, 67, 19], ⟨45, true, (56147/200000)⟩⟩, ⟨.polynomial 14, [0, 45, 8, 53, 18], ⟨59, true, (130829/1000000)⟩⟩]
def state1 : List Endpoint := [⟨59, true, (130829/1000000)⟩, ⟨45, true, (56147/200000)⟩, ⟨57, true, (61477/500000)⟩, ⟨489, true, (154671/1000000)⟩, ⟨347, true, (30057/200000)⟩, ⟨249, true, (84203/200000)⟩, ⟨138, true, (134467/1000000)⟩, ⟨38, true, (1989/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [76, 63, 74, 65, 12], ⟨235, true, (351237/1000000)⟩⟩, ⟨.polynomial 15, [77, 64, 75, 66, 31], ⟨157, true, (3723/31250)⟩⟩, ⟨.polynomial 16, [80, 48, 78, 56, 21], ⟨259, true, (298277/1000000)⟩⟩, ⟨.polynomial 17, [59, 49, 57, 1, 22], ⟨579, true, (19231/200000)⟩⟩, ⟨.polynomial 17, [23, 15, 60, 50, 58], ⟨157, false, (118577/500000)⟩⟩, ⟨.polynomial 18, [103, 63, 14, 73, 27], ⟨14, true, (163081/1000000)⟩⟩, ⟨.polynomial 19, [104, 52, 92, 71, 26], ⟨15, true, (59061/500000)⟩⟩, ⟨.polynomial 19, [105, 53, 93, 72, 40], ⟨139, true, (12281/100000)⟩⟩]
def state2 : List Endpoint := [⟨139, true, (12281/100000)⟩, ⟨15, true, (59061/500000)⟩, ⟨14, true, (163081/1000000)⟩, ⟨157, false, (118577/500000)⟩, ⟨579, true, (19231/200000)⟩, ⟨259, true, (298277/1000000)⟩, ⟨157, true, (3723/31250)⟩, ⟨235, true, (351237/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [95, 54, 94, 55, 41], ⟨189, true, (19441/200000)⟩⟩, ⟨.polynomial 21, [86, 70, 82, 77, 38], ⟨146, true, (81633/500000)⟩⟩, ⟨.polynomial 22, [84, 59, 80, 66, 21], ⟨247, true, (50361/250000)⟩⟩, ⟨.polynomial 23, [67, 52, 60, 9, 22], ⟨147, true, (919/8000)⟩⟩, ⟨.polynomial 24, [19, 67, 102, 78, 46], ⟨358, true, (110763/1000000)⟩⟩, ⟨.polynomial 25, [74, 103, 73, 6, 19, 21, 51], ⟨168, true, (6813/62500)⟩⟩, ⟨.polynomial 26, [70, 100, 10, 8, 63, 7, 31], ⟨17, true, (49359/500000)⟩⟩, ⟨.polynomial 27, [83, 87, 3, 95, 19, 88, 29], ⟨246, true, (114391/1000000)⟩⟩]
def state3 : List Endpoint := [⟨246, true, (114391/1000000)⟩, ⟨17, true, (49359/500000)⟩, ⟨168, true, (6813/62500)⟩, ⟨358, true, (110763/1000000)⟩, ⟨147, true, (919/8000)⟩, ⟨247, true, (50361/250000)⟩, ⟨146, true, (81633/500000)⟩, ⟨189, true, (19441/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 28, [109, 22, 100, 84, 108, 77, 53], ⟨468, true, (141437/1000000)⟩⟩, ⟨.polynomial 29, [1, 9, 88, 85, 22, 78, 46], ⟨469, true, (8219/50000)⟩⟩, ⟨.polynomial 30, [93, 10, 89, 83, 15, 79, 47], ⟨569, true, (143363/1000000)⟩⟩, ⟨.polynomial 31, [18, 7, 82, 96, 93, 87, 38], ⟨237, true, (333589/1000000)⟩⟩, ⟨.polynomial 32, [84, 8, 65, 88, 83, 10, 39], ⟨367, true, (228911/1000000)⟩⟩, ⟨.polynomial 33, [86, 114, 14, 88, 119, 78, 59], ⟨146, true, (4393/25000)⟩⟩, ⟨.polynomial 34, [121, 71, 22, 26, 117, 78, 43], ⟨47, true, (14967/100000)⟩⟩, ⟨.polynomial 35, [16, 72, 69, 0, 109, 79, 36], ⟨59, true, (67207/500000)⟩⟩]
def state4 : List Endpoint := [⟨59, true, (67207/500000)⟩, ⟨47, true, (14967/100000)⟩, ⟨146, true, (4393/25000)⟩, ⟨367, true, (228911/1000000)⟩, ⟨237, true, (333589/1000000)⟩, ⟨569, true, (143363/1000000)⟩, ⟨469, true, (8219/50000)⟩, ⟨468, true, (141437/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨59, true, (67207/500000)⟩, ⟨146, true, (4393/25000)⟩, ⟨367, true, (228911/1000000)⟩, ⟨237, true, (333589/1000000)⟩, ⟨569, true, (143363/1000000)⟩, ⟨469, true, (8219/50000)⟩, ⟨468, true, (141437/1000000)⟩, ⟨17, true, (49359/500000)⟩, ⟨168, true, (6813/62500)⟩, ⟨358, true, (110763/1000000)⟩, ⟨147, true, (919/8000)⟩, ⟨247, true, (50361/250000)⟩, ⟨189, true, (19441/200000)⟩, ⟨139, true, (12281/100000)⟩, ⟨15, true, (59061/500000)⟩, ⟨157, false, (118577/500000)⟩, ⟨579, true, (19231/200000)⟩, ⟨157, true, (3723/31250)⟩, ⟨57, true, (61477/500000)⟩, ⟨489, true, (154671/1000000)⟩, ⟨347, true, (30057/200000)⟩, ⟨138, true, (134467/1000000)⟩, ⟨38, true, (1989/20000)⟩, ⟨56, true, (135827/1000000)⟩, ⟨28, true, (10517/100000)⟩, ⟨579, false, (8587/50000)⟩, ⟨37, false, (168601/250000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨279, false, (643121/1000000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨125, false, (399574441621/500000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨15, false, (2009258441/3125000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (210503/1000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25169419/64000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 26, 27, 28, 30, 31, 32, 34, 35, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 76, 79, 80, 83, 84, 85, 87, 89, 90, 92, 93, 95, 96, 97, 98, 99, 101, 103, 106, 107, 108, 109, 110, 112, 114, 116, 117, 121, 122, 123, 124, 125, 126, 127, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 36, [82, 56, 76, 60, 0, 57, 27], ⟨47, true, (151433/1000000)⟩⟩, ⟨.polynomial 37, [55, 20, 53, 6, 54, 57, 29], ⟨678, true, (9717/62500)⟩⟩, ⟨.polynomial 38, [65, 18, 53, 66, 15, 56, 17], ⟨369, true, (122337/1000000)⟩⟩, ⟨.polynomial 39, [62, 10, 85, 13, 86, 20, 48], ⟨178, true, (194979/1000000)⟩⟩, ⟨.polynomial 40, [96, 2, 7, 82, 93, 66, 30], ⟨268, true, (21183/200000)⟩⟩, ⟨.polynomial 41, [14, 82, 87, 2, 27, 9, 52], ⟨689, true, (127219/1000000)⟩⟩, ⟨.polynomial 42, [74, 56, 71, 62, 73, 22, 36], ⟨379, true, (276071/1000000)⟩⟩, ⟨.polynomial 43, [54, 92, 30], ⟨356, false, (631577/1000000)⟩⟩]
def state5 : List Endpoint := [⟨356, false, (631577/1000000)⟩, ⟨379, true, (276071/1000000)⟩, ⟨689, true, (127219/1000000)⟩, ⟨268, true, (21183/200000)⟩, ⟨178, true, (194979/1000000)⟩, ⟨369, true, (122337/1000000)⟩, ⟨678, true, (9717/62500)⟩, ⟨47, true, (151433/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [93, 87, 10], ⟨37, true, (414911/1000000)⟩⟩, ⟨.polynomial 45, [94, 86, 6], ⟨39, true, (308337/1000000)⟩⟩, ⟨.polynomial 46, [9, 28, 70], ⟨45, true, (367387/1000000)⟩⟩, ⟨.polynomial 47, [95, 89, 17], ⟨48, true, (327437/1000000)⟩⟩, ⟨.polynomial 48, [93, 90, 20], ⟨18, true, (9219/31250)⟩⟩, ⟨.polynomial 49, [16, 85, 77], ⟨235, true, (519589/1000000)⟩⟩, ⟨.polynomial 50, [86, 47, 39], ⟨259, false, (721861/1000000)⟩⟩, ⟨.polynomial 51, [10, 84, 9], ⟨289, true, (163067/500000)⟩⟩]
def state6 : List Endpoint := [⟨289, true, (163067/500000)⟩, ⟨259, false, (721861/1000000)⟩, ⟨235, true, (519589/1000000)⟩, ⟨18, true, (9219/31250)⟩, ⟨48, true, (327437/1000000)⟩, ⟨45, true, (367387/1000000)⟩, ⟨39, true, (308337/1000000)⟩, ⟨37, true, (414911/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [80, 18, 70], ⟨356, true, (414911/1000000)⟩⟩, ⟨.polynomial 52, [9, 81, 71], ⟨367, false, (445577/1000000)⟩⟩, ⟨.polynomial 53, [82, 11, 34], ⟨359, true, (232613/500000)⟩⟩, ⟨.polynomial 54, [79, 29, 36], ⟨145, true, (327011/1000000)⟩⟩, ⟨.polynomial 55, [80, 76, 36], ⟨459, true, (56431/200000)⟩⟩, ⟨.polynomial 56, [38, 73, 17], ⟨158, true, (81423/200000)⟩⟩, ⟨.polynomial 57, [2, 50], ⟨149, true, (110131/1000000)⟩⟩, ⟨.polynomial 58, [12, 51], ⟨49, true, (238913/1000000)⟩⟩]
def state7 : List Endpoint := [⟨49, true, (238913/1000000)⟩, ⟨149, true, (110131/1000000)⟩, ⟨158, true, (81423/200000)⟩, ⟨459, true, (56431/200000)⟩, ⟨145, true, (327011/1000000)⟩, ⟨359, true, (232613/500000)⟩, ⟨367, false, (445577/1000000)⟩, ⟨356, true, (414911/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 59, [7, 53], ⟨346, true, (215677/1000000)⟩⟩, ⟨.polynomial 60, [18, 7], ⟨679, true, (6233/40000)⟩⟩, ⟨.polynomial 61, [6], ⟨134, false, (672989/1000000)⟩⟩, ⟨.polynomial 62, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [76, 3, 112, 113, 42, 93, 8], ⟨156, true, (199589/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [77, 4, 113, 114, 29, 10, 8], ⟨569, true, (19341/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [78, 5, 114, 115, 110, 43, 7], ⟨169, true, (49393/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 14, 54, 116, 19, 97, 90], ⟨468, true, (51513/250000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (51513/250000)⟩, ⟨169, true, (49393/500000)⟩, ⟨569, true, (19341/100000)⟩, ⟨156, true, (199589/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (672989/1000000)⟩, ⟨679, true, (6233/40000)⟩, ⟨346, true, (215677/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨468, true, (51513/250000)⟩, ⟨169, true, (49393/500000)⟩, ⟨569, true, (19341/100000)⟩, ⟨156, true, (199589/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (672989/1000000)⟩, ⟨679, true, (6233/40000)⟩, ⟨49, true, (238913/1000000)⟩, ⟨149, true, (110131/1000000)⟩, ⟨158, true, (81423/200000)⟩, ⟨359, true, (232613/500000)⟩, ⟨356, true, (414911/1000000)⟩, ⟨289, true, (163067/500000)⟩, ⟨259, false, (721861/1000000)⟩, ⟨235, true, (519589/1000000)⟩, ⟨18, true, (9219/31250)⟩, ⟨48, true, (327437/1000000)⟩, ⟨45, true, (367387/1000000)⟩, ⟨39, true, (308337/1000000)⟩, ⟨37, true, (414911/1000000)⟩, ⟨369, true, (122337/1000000)⟩, ⟨146, true, (4393/25000)⟩, ⟨367, true, (228911/1000000)⟩, ⟨237, true, (333589/1000000)⟩, ⟨168, true, (6813/62500)⟩, ⟨358, true, (110763/1000000)⟩, ⟨147, true, (919/8000)⟩, ⟨247, true, (50361/250000)⟩, ⟨189, true, (19441/200000)⟩, ⟨139, true, (12281/100000)⟩, ⟨15, true, (59061/500000)⟩, ⟨57, true, (61477/500000)⟩, ⟨347, true, (30057/200000)⟩, ⟨138, true, (134467/1000000)⟩, ⟨38, true, (1989/20000)⟩, ⟨56, true, (135827/1000000)⟩, ⟨28, true, (10517/100000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨125, false, (399574441621/500000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨15, false, (2009258441/3125000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (210503/1000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25169419/64000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 33, 34, 35, 40, 41, 42, 43, 44, 45, 46, 50, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 112, 114, 116, 117, 118, 119, 120, 122, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [56, 11, 35, 84, 82, 25], ⟨568, true, (352151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 69, 32, 20, 17, 71, 65], ⟨478, true, (5917/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [55, 2, 82, 85, 19, 84], ⟨56, true, (74083/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [56, 3, 83, 86, 59, 75, 28], ⟨356, false, (146309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [57, 4, 84, 87, 58, 8], ⟨456, false, (243151/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [58, 5, 85, 88, 56, 69], ⟨568, false, (123349/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [57, 5, 86, 3, 96, 20, 85], ⟨236, true, (13841/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [56, 75, 83, 30, 97, 63], ⟨37, false, (631199/1000000)⟩⟩]
def state9 : List Endpoint := [⟨37, false, (631199/1000000)⟩, ⟨236, true, (13841/100000)⟩, ⟨568, false, (123349/200000)⟩, ⟨456, false, (243151/500000)⟩, ⟨356, false, (146309/250000)⟩, ⟨56, true, (74083/500000)⟩, ⟨478, true, (5917/50000)⟩, ⟨568, true, (352151/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [57, 76, 84, 31, 44, 42, 59], ⟨78, false, (626987/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [58, 77, 85, 32, 88, 52], ⟨278, false, (300489/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 77, 85, 3, 37, 42, 36], ⟨467, true, (66259/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [59, 78, 86, 4, 23, 77, 39], ⟨689, true, (63813/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 32, 85, 5, 101, 97, 93], ⟨16, true, (14563/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [57, 16, 88, 90, 92, 38, 46], ⟨368, true, (24973/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [10, 74, 36, 82, 101, 68, 97], ⟨47, false, (43759/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 75, 37, 83, 101, 12], ⟨57, true, (33457/250000)⟩⟩]
def state10 : List Endpoint := [⟨57, true, (33457/250000)⟩, ⟨47, false, (43759/125000)⟩, ⟨368, true, (24973/250000)⟩, ⟨16, true, (14563/125000)⟩, ⟨689, true, (63813/500000)⟩, ⟨467, true, (66259/500000)⟩, ⟨278, false, (300489/500000)⟩, ⟨78, false, (626987/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [12, 76, 38, 84, 58, 83], ⟨137, false, (143043/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [13, 77, 39, 85, 13], ⟨367, false, (99809/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [14, 78, 40, 86, 89, 58, 39], ⟨147, false, (17957/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [15, 79, 41, 87, 88, 22], ⟨157, true, (1911/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [16, 80, 42, 88, 30, 22], ⟨579, true, (13083/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [17, 81, 43, 89, 50, 82, 22], ⟨179, true, (3083/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 2, 48, 87, 105, 19, 9], ⟨67, true, (28141/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [63, 3, 49, 88, 69, 67], ⟨127, false, (165553/250000)⟩⟩]
def state11 : List Endpoint := [⟨127, false, (165553/250000)⟩, ⟨67, true, (28141/250000)⟩, ⟨179, true, (3083/31250)⟩, ⟨579, true, (13083/125000)⟩, ⟨157, true, (1911/15625)⟩, ⟨147, false, (17957/100000)⟩, ⟨367, false, (99809/250000)⟩, ⟨137, false, (143043/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [64, 4, 50, 89, 96, 95], ⟨347, true, (31459/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [65, 5, 51, 90, 95, 50, 58], ⟨378, true, (13317/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [65, 5, 88, 91, 43, 33], ⟨47, true, (157617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,9, false⟩, [66, 6, 89, 92, 72, 40], ⟨279, false, (607983/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [67, 7, 90, 93, 99, 97, 57], ⟨137, true, (184133/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [68, 8, 91, 94, 69, 90], ⟨157, false, (36991/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [69, 9, 92, 95, 93, 39, 58], ⟨178, true, (105459/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [70, 10, 93, 96, 31, 30, 19], ⟨678, true, (208939/1000000)⟩⟩]
def state12 : List Endpoint := [⟨678, true, (208939/1000000)⟩, ⟨178, true, (105459/500000)⟩, ⟨157, false, (36991/200000)⟩, ⟨137, true, (184133/500000)⟩, ⟨279, false, (607983/1000000)⟩, ⟨47, true, (157617/1000000)⟩, ⟨378, true, (13317/125000)⟩, ⟨347, true, (31459/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨678, true, (208939/1000000)⟩, ⟨178, true, (105459/500000)⟩, ⟨157, false, (36991/200000)⟩, ⟨137, true, (184133/500000)⟩, ⟨279, false, (607983/1000000)⟩, ⟨47, true, (157617/1000000)⟩, ⟨378, true, (13317/125000)⟩, ⟨347, true, (31459/200000)⟩, ⟨127, false, (165553/250000)⟩, ⟨67, true, (28141/250000)⟩, ⟨179, true, (3083/31250)⟩, ⟨579, true, (13083/125000)⟩, ⟨157, true, (1911/15625)⟩, ⟨147, false, (17957/100000)⟩, ⟨367, false, (99809/250000)⟩, ⟨137, false, (143043/250000)⟩, ⟨57, true, (33457/250000)⟩, ⟨47, false, (43759/125000)⟩, ⟨368, true, (24973/250000)⟩, ⟨16, true, (14563/125000)⟩, ⟨467, true, (66259/500000)⟩, ⟨278, false, (300489/500000)⟩, ⟨78, false, (626987/1000000)⟩, ⟨37, false, (631199/1000000)⟩, ⟨236, true, (13841/100000)⟩, ⟨568, false, (123349/200000)⟩, ⟨456, false, (243151/500000)⟩, ⟨356, false, (146309/250000)⟩, ⟨478, true, (5917/50000)⟩, ⟨468, true, (51513/250000)⟩, ⟨169, true, (49393/500000)⟩, ⟨156, true, (199589/1000000)⟩, ⟨134, false, (672989/1000000)⟩, ⟨679, true, (6233/40000)⟩, ⟨149, true, (110131/1000000)⟩, ⟨359, true, (232613/500000)⟩, ⟨356, true, (414911/1000000)⟩, ⟨235, true, (519589/1000000)⟩, ⟨18, true, (9219/31250)⟩, ⟨39, true, (308337/1000000)⟩, ⟨168, true, (6813/62500)⟩, ⟨358, true, (110763/1000000)⟩, ⟨147, true, (919/8000)⟩, ⟨15, true, (59061/500000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨15, false, (2009258441/3125000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 35, 37, 38, 40, 42, 43, 46, 47, 50, 56, 57, 58, 62, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [25, 0, 63, 64, 43, 19, 38], ⟨17, true, (143969/1000000)⟩⟩, ⟨.polynomial 63, [36, 61], ⟨59, true, (19381/125000)⟩⟩, ⟨.polynomial 64, [85, 47], ⟨89, true, (328259/1000000)⟩⟩, ⟨.polynomial 65, [90, 12, 78], ⟨27, true, (74641/250000)⟩⟩, ⟨.polynomial 66, [89, 23, 73], ⟨13, true, (37813/125000)⟩⟩, ⟨.polynomial 67, [10, 21, 73], ⟨45, true, (76889/200000)⟩⟩, ⟨.polynomial 68, [90, 87, 35], ⟨48, true, (98013/250000)⟩⟩, ⟨.polynomial 69, [26, 88, 47], ⟨18, true, (19907/62500)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (19907/62500)⟩, ⟨48, true, (98013/250000)⟩, ⟨45, true, (76889/200000)⟩, ⟨13, true, (37813/125000)⟩, ⟨27, true, (74641/250000)⟩, ⟨89, true, (328259/1000000)⟩, ⟨59, true, (19381/125000)⟩, ⟨17, true, (143969/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [32, 84, 77], ⟨123, true, (32441/100000)⟩⟩, ⟨.polynomial 71, [84, 83, 42], ⟨279, true, (13673/40000)⟩⟩, ⟨.polynomial 1, [80, 13, 22], ⟨135, true, (58357/100000)⟩⟩, ⟨.polynomial 2, [79, 53, 23], ⟨145, true, (330179/1000000)⟩⟩, ⟨.polynomial 72, [80, 32, 76], ⟨456, true, (159259/500000)⟩⟩, ⟨.polynomial 3, [81, 79, 24], ⟨459, true, (36333/125000)⟩⟩, ⟨.polynomial 73, [26, 77, 15], ⟨158, true, (213111/500000)⟩⟩, ⟨.polynomial 74, [79, 78, 15], ⟨568, true, (394939/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (394939/1000000)⟩, ⟨158, true, (213111/500000)⟩, ⟨459, true, (36333/125000)⟩, ⟨456, true, (159259/500000)⟩, ⟨145, true, (330179/1000000)⟩, ⟨135, true, (58357/100000)⟩, ⟨279, true, (13673/40000)⟩, ⟨123, true, (32441/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [102, 98, 11, 14, 75], ⟨15, true, (68167/500000)⟩⟩, ⟨.polynomial 6, [11, 98, 101, 100, 74], ⟨56, true, (150547/1000000)⟩⟩, ⟨.polynomial 7, [107, 59, 104, 98, 71], ⟨38, true, (20339/200000)⟩⟩, ⟨.polynomial 8, [10, 90, 99, 91, 73], ⟨138, true, (35427/250000)⟩⟩, ⟨.polynomial 75, [93, 54, 92, 6, 67], ⟨349, true, (82371/200000)⟩⟩, ⟨.polynomial 76, [67, 34, 9, 87, 89], ⟨149, false, (180283/500000)⟩⟩, ⟨.polynomial 77, [108, 86, 4, 92, 49], ⟨57, true, (134207/1000000)⟩⟩, ⟨.polynomial 14, [17, 88, 6, 9, 70], ⟨59, true, (86519/500000)⟩⟩]
def state15 : List Endpoint := [⟨59, true, (86519/500000)⟩, ⟨57, true, (134207/1000000)⟩, ⟨149, false, (180283/500000)⟩, ⟨349, true, (82371/200000)⟩, ⟨138, true, (35427/250000)⟩, ⟨38, true, (20339/200000)⟩, ⟨56, true, (150547/1000000)⟩, ⟨15, true, (68167/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 78, [13, 88, 94, 55, 51], ⟨157, true, (124451/1000000)⟩⟩, ⟨.polynomial 18, [20, 13, 8, 97, 74], ⟨14, true, (25689/125000)⟩⟩, ⟨.polynomial 19, [21, 91, 108, 15, 82], ⟨139, true, (32041/250000)⟩⟩, ⟨.polynomial 79, [1, 92, 109, 15, 5], ⟨15, true, (138169/1000000)⟩⟩, ⟨.polynomial 20, [20, 93, 110, 13, 84], ⟨189, true, (2693/25000)⟩⟩, ⟨.polynomial 80, [101, 39, 2, 71, 44], ⟨149, true, (61521/500000)⟩⟩, ⟨.polynomial 81, [47, 32, 7, 72, 98], ⟨17, false, (132609/250000)⟩⟩, ⟨.polynomial 82, [48, 75, 8, 97, 99], ⟨79, false, (25613/50000)⟩⟩]
def state16 : List Endpoint := [⟨79, false, (25613/50000)⟩, ⟨17, false, (132609/250000)⟩, ⟨149, true, (61521/500000)⟩, ⟨189, true, (2693/25000)⟩, ⟨15, true, (138169/1000000)⟩, ⟨139, true, (32041/250000)⟩, ⟨14, true, (25689/125000)⟩, ⟨157, true, (124451/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [109, 98, 22, 100, 76], ⟨247, true, (29433/125000)⟩⟩, ⟨.polynomial 23, [101, 43, 99, 8, 77], ⟨147, true, (7551/62500)⟩⟩, ⟨.polynomial 23, [102, 44, 100, 9, 47], ⟨579, true, (115547/1000000)⟩⟩, ⟨.polynomial 23, [48, 79, 101, 10, 103], ⟨179, false, (41431/200000)⟩⟩, ⟨.polynomial 83, [104, 69, 102, 100, 80], ⟨467, true, (67371/500000)⟩⟩, ⟨.polynomial 24, [18, 104, 120, 108, 94], ⟨358, true, (27769/250000)⟩⟩, ⟨.polynomial 25, [107, 121, 56, 10, 18, 20, 98], ⟨168, true, (115849/1000000)⟩⟩, ⟨.polynomial 84, [9, 124, 12, 123, 18, 58, 71], ⟨69, true, (26503/250000)⟩⟩]
def state17 : List Endpoint := [⟨69, true, (26503/250000)⟩, ⟨168, true, (115849/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨467, true, (67371/500000)⟩, ⟨179, false, (41431/200000)⟩, ⟨579, true, (115547/1000000)⟩, ⟨147, true, (7551/62500)⟩, ⟨247, true, (29433/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 27, [112, 115, 6, 64, 47, 116, 55], ⟨246, true, (36631/250000)⟩⟩, ⟨.polynomial 85, [15, 77, 60, 114, 125, 30, 101], ⟨146, true, (181083/1000000)⟩⟩, ⟨.polynomial 86, [126, 4, 123, 115, 35, 78, 102], ⟨468, true, (216153/1000000)⟩⟩, ⟨.polynomial 87, [37, 16, 29, 38, 19, 115, 92], ⟨49, true, (853/3125)⟩⟩, ⟨.polynomial 88, [38, 62, 111, 129, 37, 80, 99], ⟨346, true, (240051/1000000)⟩⟩, ⟨.polynomial 31, [82, 11, 115, 124, 122, 117, 92], ⟨237, true, (38507/100000)⟩⟩, ⟨.polynomial 32, [82, 12, 110, 118, 116, 4, 93], ⟨367, true, (68553/250000)⟩⟩, ⟨.polynomial 33, [36, 131, 19, 2, 42, 34, 107], ⟨146, true, (213611/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (213611/1000000)⟩, ⟨367, true, (68553/250000)⟩, ⟨237, true, (38507/100000)⟩, ⟨346, true, (240051/1000000)⟩, ⟨49, true, (853/3125)⟩, ⟨468, true, (216153/1000000)⟩, ⟨146, true, (181083/1000000)⟩, ⟨246, true, (36631/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨146, true, (213611/1000000)⟩, ⟨367, true, (68553/250000)⟩, ⟨237, true, (38507/100000)⟩, ⟨346, true, (240051/1000000)⟩, ⟨49, true, (853/3125)⟩, ⟨468, true, (216153/1000000)⟩, ⟨246, true, (36631/250000)⟩, ⟨69, true, (26503/250000)⟩, ⟨168, true, (115849/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨467, true, (67371/500000)⟩, ⟨179, false, (41431/200000)⟩, ⟨579, true, (115547/1000000)⟩, ⟨147, true, (7551/62500)⟩, ⟨247, true, (29433/125000)⟩, ⟨79, false, (25613/50000)⟩, ⟨17, false, (132609/250000)⟩, ⟨149, true, (61521/500000)⟩, ⟨189, true, (2693/25000)⟩, ⟨15, true, (138169/1000000)⟩, ⟨139, true, (32041/250000)⟩, ⟨14, true, (25689/125000)⟩, ⟨157, true, (124451/1000000)⟩, ⟨59, true, (86519/500000)⟩, ⟨57, true, (134207/1000000)⟩, ⟨138, true, (35427/250000)⟩, ⟨38, true, (20339/200000)⟩, ⟨56, true, (150547/1000000)⟩, ⟨568, true, (394939/1000000)⟩, ⟨135, true, (58357/100000)⟩, ⟨48, true, (98013/250000)⟩, ⟨45, true, (76889/200000)⟩, ⟨13, true, (37813/125000)⟩, ⟨27, true, (74641/250000)⟩, ⟨89, true, (328259/1000000)⟩, ⟨17, true, (143969/1000000)⟩, ⟨157, false, (36991/200000)⟩, ⟨137, true, (184133/500000)⟩, ⟨279, false, (607983/1000000)⟩, ⟨378, true, (13317/125000)⟩, ⟨347, true, (31459/200000)⟩, ⟨127, false, (165553/250000)⟩, ⟨67, true, (28141/250000)⟩, ⟨179, true, (3083/31250)⟩, ⟨147, false, (17957/100000)⟩, ⟨367, false, (99809/250000)⟩, ⟨16, true, (14563/125000)⟩, ⟨278, false, (300489/500000)⟩, ⟨78, false, (626987/1000000)⟩, ⟨37, false, (631199/1000000)⟩, ⟨568, false, (123349/200000)⟩, ⟨456, false, (243151/500000)⟩, ⟨478, true, (5917/50000)⟩, ⟨169, true, (49393/500000)⟩, ⟨156, true, (199589/1000000)⟩, ⟨39, true, (308337/1000000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 32, 37, 41, 42, 43, 44, 45, 47, 50, 51, 52, 54, 55, 56, 57, 58, 61, 62, 67, 69, 70, 71, 73, 74, 76, 78, 79, 87, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 34, [97, 77, 23, 40, 55, 79, 60], ⟨47, true, (32729/200000)⟩⟩, ⟨.polynomial 35, [20, 78, 77, 0, 94, 80, 45], ⟨59, true, (8179/40000)⟩⟩, ⟨.polynomial 36, [96, 79, 36, 81, 0, 54, 59], ⟨47, true, (21921/125000)⟩⟩, ⟨.polynomial 89, [57, 80, 56, 82, 79, 13, 47], ⟨569, true, (28039/125000)⟩⟩, ⟨.polynomial 38, [84, 16, 57, 85, 24, 79, 40], ⟨369, true, (21527/125000)⟩⟩, ⟨.polynomial 90, [5, 17, 58, 84, 22, 80, 41], ⟨469, true, (244989/1000000)⟩⟩, ⟨.polynomial 91, [14, 18, 24, 81, 59, 80, 42], ⟨689, true, (17621/100000)⟩⟩, ⟨.polynomial 92, [36, 49, 26, 8, 39, 82, 78], ⟨167, true, (76539/500000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (76539/500000)⟩, ⟨689, true, (17621/100000)⟩, ⟨469, true, (244989/1000000)⟩, ⟨369, true, (21527/125000)⟩, ⟨569, true, (28039/125000)⟩, ⟨47, true, (21921/125000)⟩, ⟨59, true, (8179/40000)⟩, ⟨47, true, (32729/200000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 93, [87, 1, 20, 13, 85, 36, 66], ⟨678, true, (43659/200000)⟩⟩, ⟨.polynomial 41, [18, 16, 103, 4, 35, 5, 80], ⟨689, true, (179107/1000000)⟩⟩, ⟨.polynomial 94, [41, 53, 29, 87, 31, 22, 69], ⟨79, true, (171071/1000000)⟩⟩, ⟨.polynomial 95, [89, 0, 105, 88, 41, 23, 80], ⟨789, true, (10037/50000)⟩⟩, ⟨.polynomial 42, [96, 55, 41, 89, 95, 24, 71], ⟨379, true, (305891/1000000)⟩⟩, ⟨.polynomial 96, [109, 108, 16], ⟨34, true, (426051/1000000)⟩⟩, ⟨.polynomial 44, [63, 56, 15], ⟨36, false, (244423/1000000)⟩⟩, ⟨.polynomial 44, [111, 57, 16], ⟨37, true, (14993/31250)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (14993/31250)⟩, ⟨36, false, (244423/1000000)⟩, ⟨34, true, (426051/1000000)⟩, ⟨379, true, (305891/1000000)⟩, ⟨789, true, (10037/50000)⟩, ⟨79, true, (171071/1000000)⟩, ⟨689, true, (179107/1000000)⟩, ⟨678, true, (43659/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 45, [112, 23, 11], ⟨39, true, (92807/250000)⟩⟩, ⟨.polynomial 46, [14, 41, 96], ⟨45, true, (16103/40000)⟩⟩, ⟨.polynomial 47, [113, 110, 23], ⟨48, true, (402153/1000000)⟩⟩, ⟨.polynomial 97, [43, 35, 55], ⟨15, false, (9081/15625)⟩⟩, ⟨.polynomial 98, [44, 35, 76], ⟨59, false, (549793/1000000)⟩⟩, ⟨.polynomial 48, [67, 113, 29], ⟨18, true, (325353/1000000)⟩⟩, ⟨.polynomial 99, [114, 29, 12], ⟨89, true, (378119/1000000)⟩⟩, ⟨.polynomial 49, [25, 111, 104], ⟨235, true, (57107/100000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (57107/100000)⟩, ⟨89, true, (378119/1000000)⟩, ⟨18, true, (325353/1000000)⟩, ⟨59, false, (549793/1000000)⟩, ⟨15, false, (9081/15625)⟩, ⟨48, true, (402153/1000000)⟩, ⟨45, true, (16103/40000)⟩, ⟨39, true, (92807/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 100, [112, 65, 60], ⟨125, false, (754167/1000000)⟩⟩, ⟨.polynomial 101, [112, 111, 17], ⟨127, true, (169539/500000)⟩⟩, ⟨.polynomial 102, [107, 63, 48], ⟨135, true, (585717/1000000)⟩⟩, ⟨.polynomial 52, [108, 28, 102], ⟨356, true, (115053/250000)⟩⟩, ⟨.polynomial 53, [109, 15, 40], ⟨359, true, (257219/500000)⟩⟩, ⟨.polynomial 54, [108, 42, 51], ⟨145, true, (338267/1000000)⟩⟩, ⟨.polynomial 103, [109, 40, 105], ⟨456, true, (160371/500000)⟩⟩, ⟨.polynomial 55, [110, 108, 43], ⟨459, true, (301547/1000000)⟩⟩]
def state22 : List Endpoint := [⟨459, true, (301547/1000000)⟩, ⟨456, true, (160371/500000)⟩, ⟨145, true, (338267/1000000)⟩, ⟨359, true, (257219/500000)⟩, ⟨356, true, (115053/250000)⟩, ⟨135, true, (585717/1000000)⟩, ⟨127, true, (169539/500000)⟩, ⟨125, false, (754167/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 104, [76, 109, 43], ⟨149, false, (11749/40000)⟩⟩, ⟨.polynomial 105, [108, 107, 24], ⟨568, true, (80859/200000)⟩⟩, ⟨.polynomial 106, [67, 72], ⟨29, true, (121123/1000000)⟩⟩, ⟨.polynomial 59, [7, 86], ⟨346, true, (241441/1000000)⟩⟩, ⟨.polynomial 60, [23, 81], ⟨679, true, (186513/1000000)⟩⟩, ⟨.polynomial 61, [7], ⟨134, false, (661733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [111, 44, 133, 136, 73, 12, 51], ⟨167, true, (3973/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [111, 3, 134, 135, 58, 12, 9], ⟨156, true, (54503/250000)⟩⟩]
def state23 : List Endpoint := [⟨156, true, (54503/250000)⟩, ⟨167, true, (3973/25000)⟩, ⟨134, false, (661733/1000000)⟩, ⟨679, true, (186513/1000000)⟩, ⟨346, true, (241441/1000000)⟩, ⟨29, true, (121123/1000000)⟩, ⟨568, true, (80859/200000)⟩, ⟨149, false, (11749/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨156, true, (54503/250000)⟩, ⟨167, true, (3973/25000)⟩, ⟨134, false, (661733/1000000)⟩, ⟨679, true, (186513/1000000)⟩, ⟨346, true, (241441/1000000)⟩, ⟨29, true, (121123/1000000)⟩, ⟨568, true, (80859/200000)⟩, ⟨149, false, (11749/40000)⟩, ⟨459, true, (301547/1000000)⟩, ⟨456, true, (160371/500000)⟩, ⟨359, true, (257219/500000)⟩, ⟨356, true, (115053/250000)⟩, ⟨135, true, (585717/1000000)⟩, ⟨125, false, (754167/1000000)⟩, ⟨235, true, (57107/100000)⟩, ⟨89, true, (378119/1000000)⟩, ⟨18, true, (325353/1000000)⟩, ⟨59, false, (549793/1000000)⟩, ⟨15, false, (9081/15625)⟩, ⟨48, true, (402153/1000000)⟩, ⟨45, true, (16103/40000)⟩, ⟨39, true, (92807/250000)⟩, ⟨37, true, (14993/31250)⟩, ⟨36, false, (244423/1000000)⟩, ⟨34, true, (426051/1000000)⟩, ⟨379, true, (305891/1000000)⟩, ⟨789, true, (10037/50000)⟩, ⟨689, true, (179107/1000000)⟩, ⟨469, true, (244989/1000000)⟩, ⟨369, true, (21527/125000)⟩, ⟨59, true, (8179/40000)⟩, ⟨146, true, (213611/1000000)⟩, ⟨367, true, (68553/250000)⟩, ⟨237, true, (38507/100000)⟩, ⟨49, true, (853/3125)⟩, ⟨168, true, (115849/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨147, true, (7551/62500)⟩, ⟨247, true, (29433/125000)⟩, ⟨149, true, (61521/500000)⟩, ⟨15, true, (138169/1000000)⟩, ⟨139, true, (32041/250000)⟩, ⟨57, true, (134207/1000000)⟩, ⟨138, true, (35427/250000)⟩, ⟨38, true, (20339/200000)⟩, ⟨56, true, (150547/1000000)⟩, ⟨13, true, (37813/125000)⟩, ⟨157, false, (36991/200000)⟩, ⟨378, true, (13317/125000)⟩, ⟨347, true, (31459/200000)⟩, ⟨67, true, (28141/250000)⟩, ⟨278, false, (300489/500000)⟩, ⟨78, false, (626987/1000000)⟩, ⟨37, false, (631199/1000000)⟩, ⟨568, false, (123349/200000)⟩, ⟨456, false, (243151/500000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 34, 35, 38, 40, 41, 42, 44, 48, 49, 53, 54, 57, 59, 60, 64, 65, 66, 67, 72, 76, 79, 80, 82, 87, 88, 89, 90, 91, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [72, 4, 94, 95, 30, 10, 8], ⟨569, true, (50931/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [73, 5, 95, 96, 93, 42, 40], ⟨169, true, (50519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 13, 47, 97, 21, 83, 79], ⟨468, true, (258359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 83, 45, 25, 22, 84, 80], ⟨478, true, (25283/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [57, 36, 54, 99, 48, 56], ⟨68, false, (224657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [73, 2, 96, 99, 25, 98], ⟨56, true, (76539/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [74, 3, 97, 100, 77, 89, 42], ⟨356, false, (73149/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [74, 13, 98, 1, 106, 21, 97], ⟨236, true, (14389/100000)⟩⟩]
def state24 : List Endpoint := [⟨236, true, (14389/100000)⟩, ⟨356, false, (73149/125000)⟩, ⟨56, true, (76539/500000)⟩, ⟨68, false, (224657/1000000)⟩, ⟨478, true, (25283/200000)⟩, ⟨468, true, (258359/1000000)⟩, ⟨169, true, (50519/500000)⟩, ⟨569, true, (50931/200000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [73, 88, 95, 41, 13, 29, 38], ⟨79, true, (196339/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [74, 89, 96, 42, 73, 22], ⟨127, false, (644813/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 89, 96, 2, 48, 59, 47], ⟨467, true, (5707/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 40, 95, 3, 109, 57, 103], ⟨16, true, (59737/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [2, 13, 97, 98, 102, 55, 60], ⟨368, true, (101977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 87, 45, 93, 84, 36], ⟨37, false, (312887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [7, 88, 46, 94, 38, 83, 108], ⟨47, false, (344841/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 89, 47, 95, 111, 9], ⟨57, true, (134619/1000000)⟩⟩]
def state25 : List Endpoint := [⟨57, true, (134619/1000000)⟩, ⟨47, false, (344841/1000000)⟩, ⟨37, false, (312887/500000)⟩, ⟨368, true, (101977/1000000)⟩, ⟨16, true, (59737/500000)⟩, ⟨467, true, (5707/40000)⟩, ⟨127, false, (644813/1000000)⟩, ⟨79, true, (196339/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 90, 48, 96, 60, 83, 11], ⟨78, false, (307751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [10, 91, 49, 97, 78, 96], ⟨137, false, (11443/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [11, 92, 50, 98, 11], ⟨367, false, (49899/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [12, 93, 51, 99, 101, 78, 50], ⟨147, false, (173529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [13, 94, 52, 100, 32, 20], ⟨157, true, (12773/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [14, 95, 53, 101, 31, 20], ⟨579, true, (4889/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [81, 1, 59, 100, 116, 16, 10], ⟨67, true, (115313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [82, 2, 60, 101, 104, 59, 66], ⟨378, true, (108411/1000000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (108411/1000000)⟩, ⟨67, true, (115313/1000000)⟩, ⟨579, true, (4889/40000)⟩, ⟨157, true, (12773/100000)⟩, ⟨147, false, (173529/1000000)⟩, ⟨367, false, (49899/125000)⟩, ⟨137, false, (11443/20000)⟩, ⟨78, false, (307751/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [79, 98, 13, 102, 63, 99, 22], ⟨179, true, (50141/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,4, false⟩, [83, 3, 101, 103, 45, 59], ⟨47, true, (2744/15625)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [84, 4, 102, 104, 45, 119, 41], ⟨78, true, (14639/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [85, 5, 103, 105, 109, 39, 68], ⟨137, true, (198073/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,6, true⟩, [86, 6, 104, 106, 37, 56], ⟨467, true, (14707/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [87, 7, 105, 107, 26, 35, 56], ⟨678, true, (10589/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [84, 0, 103, 104, 70, 18, 46], ⟨17, true, (158543/1000000)⟩⟩, ⟨.polynomial 0, [53, 15, 111], ⟨35, true, (141479/200000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (141479/200000)⟩, ⟨17, true, (158543/1000000)⟩, ⟨678, true, (10589/40000)⟩, ⟨467, true, (14707/100000)⟩, ⟨137, true, (198073/500000)⟩, ⟨78, true, (14639/31250)⟩, ⟨47, true, (2744/15625)⟩, ⟨179, true, (50141/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨35, true, (141479/200000)⟩, ⟨17, true, (158543/1000000)⟩, ⟨678, true, (10589/40000)⟩, ⟨467, true, (14707/100000)⟩, ⟨137, true, (198073/500000)⟩, ⟨78, true, (14639/31250)⟩, ⟨47, true, (2744/15625)⟩, ⟨179, true, (50141/500000)⟩, ⟨378, true, (108411/1000000)⟩, ⟨67, true, (115313/1000000)⟩, ⟨579, true, (4889/40000)⟩, ⟨157, true, (12773/100000)⟩, ⟨147, false, (173529/1000000)⟩, ⟨367, false, (49899/125000)⟩, ⟨137, false, (11443/20000)⟩, ⟨78, false, (307751/500000)⟩, ⟨57, true, (134619/1000000)⟩, ⟨47, false, (344841/1000000)⟩, ⟨37, false, (312887/500000)⟩, ⟨368, true, (101977/1000000)⟩, ⟨16, true, (59737/500000)⟩, ⟨127, false, (644813/1000000)⟩, ⟨79, true, (196339/1000000)⟩, ⟨236, true, (14389/100000)⟩, ⟨356, false, (73149/125000)⟩, ⟨56, true, (76539/500000)⟩, ⟨478, true, (25283/200000)⟩, ⟨468, true, (258359/1000000)⟩, ⟨169, true, (50519/500000)⟩, ⟨569, true, (50931/200000)⟩, ⟨156, true, (54503/250000)⟩, ⟨134, false, (661733/1000000)⟩, ⟨679, true, (186513/1000000)⟩, ⟨149, false, (11749/40000)⟩, ⟨356, true, (115053/250000)⟩, ⟨235, true, (57107/100000)⟩, ⟨89, true, (378119/1000000)⟩, ⟨59, false, (549793/1000000)⟩, ⟨15, false, (9081/15625)⟩, ⟨39, true, (92807/250000)⟩, ⟨379, true, (305891/1000000)⟩, ⟨789, true, (10037/50000)⟩, ⟨59, true, (8179/40000)⟩, ⟨367, true, (68553/250000)⟩, ⟨168, true, (115849/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨147, true, (7551/62500)⟩, ⟨149, true, (61521/500000)⟩, ⟨38, true, (20339/200000)⟩, ⟨157, false, (36991/200000)⟩, ⟨278, false, (300489/500000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 35, 39, 43, 46, 47, 49, 50, 53, 57, 58, 62, 64, 67, 68, 69, 71, 76, 79, 83, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 129, 130, 131] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 66, [87, 20, 72], ⟨13, true, (152737/500000)⟩⟩, ⟨.polynomial 107, [88, 10, 44], ⟨37, true, (19301/40000)⟩⟩, ⟨.polynomial 67, [8, 18, 73], ⟨45, true, (80647/200000)⟩⟩, ⟨.polynomial 68, [89, 87, 30], ⟨48, true, (444359/1000000)⟩⟩, ⟨.polynomial 108, [20, 9, 70], ⟨58, true, (696067/1000000)⟩⟩, ⟨.polynomial 69, [25, 89, 49], ⟨18, true, (328323/1000000)⟩⟩, ⟨.polynomial 109, [15, 90, 8], ⟨78, true, (236519/500000)⟩⟩, ⟨.polynomial 70, [30, 86, 79], ⟨123, true, (32989/100000)⟩⟩]
def state28 : List Endpoint := [⟨123, true, (32989/100000)⟩, ⟨78, true, (236519/500000)⟩, ⟨18, true, (328323/1000000)⟩, ⟨58, true, (696067/1000000)⟩, ⟨48, true, (444359/1000000)⟩, ⟨45, true, (80647/200000)⟩, ⟨37, true, (19301/40000)⟩, ⟨13, true, (152737/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 110, [89, 85, 37], ⟨259, true, (88131/200000)⟩⟩, ⟨.polynomial 71, [87, 86, 41], ⟨279, true, (372513/1000000)⟩⟩, ⟨.polynomial 1, [83, 14, 21], ⟨135, true, (154219/250000)⟩⟩, ⟨.polynomial 111, [84, 51, 21], ⟨359, true, (130279/250000)⟩⟩, ⟨.polynomial 2, [83, 58, 23], ⟨145, true, (170773/500000)⟩⟩, ⟨.polynomial 72, [84, 16, 80], ⟨456, true, (33307/100000)⟩⟩, ⟨.polynomial 3, [85, 83, 24], ⟨459, true, (12329/40000)⟩⟩, ⟨.polynomial 112, [81, 25, 56], ⟨589, true, (83193/200000)⟩⟩]
def state29 : List Endpoint := [⟨589, true, (83193/200000)⟩, ⟨459, true, (12329/40000)⟩, ⟨456, true, (33307/100000)⟩, ⟨145, true, (170773/500000)⟩, ⟨359, true, (130279/250000)⟩, ⟨135, true, (154219/250000)⟩, ⟨279, true, (372513/1000000)⟩, ⟨259, true, (88131/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 5, [16, 101, 15, 58, 79], ⟨15, true, (156893/1000000)⟩⟩, ⟨.polynomial 113, [17, 101, 65, 42, 78], ⟨36, true, (93121/1000000)⟩⟩, ⟨.polynomial 114, [15, 12, 14, 1, 79], ⟨14, true, (231339/1000000)⟩⟩, ⟨.polynomial 7, [109, 64, 19, 102, 78], ⟨38, true, (103427/1000000)⟩⟩, ⟨.polynomial 8, [12, 94, 103, 95, 80], ⟨138, true, (142581/1000000)⟩⟩, ⟨.polynomial 115, [97, 0, 95, 10, 52], ⟨358, true, (116773/1000000)⟩⟩, ⟨.polynomial 75, [98, 69, 97, 7, 76], ⟨349, true, (438743/1000000)⟩⟩, ⟨.polynomial 116, [82, 74, 103, 11, 14], ⟨357, false, (11053/62500)⟩⟩]
def state30 : List Endpoint := [⟨357, false, (11053/62500)⟩, ⟨349, true, (438743/1000000)⟩, ⟨358, true, (116773/1000000)⟩, ⟨138, true, (142581/1000000)⟩, ⟨38, true, (103427/1000000)⟩, ⟨14, true, (231339/1000000)⟩, ⟨36, true, (93121/1000000)⟩, ⟨15, true, (156893/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 78, [13, 91, 97, 54, 48], ⟨157, true, (66341/500000)⟩⟩, ⟨.polynomial 19, [24, 93, 110, 14, 63], ⟨139, true, (18449/125000)⟩⟩, ⟨.polynomial 79, [7, 94, 111, 13, 59], ⟨15, true, (45347/250000)⟩⟩, ⟨.polynomial 80, [102, 34, 1, 73, 41], ⟨149, true, (32521/250000)⟩⟩, ⟨.polynomial 117, [10, 95, 37, 62, 41], ⟨56, true, (77317/500000)⟩⟩, ⟨.polynomial 118, [27, 96, 38, 102, 42], ⟨57, true, (69639/500000)⟩⟩, ⟨.polynomial 119, [0, 38, 23, 103, 48], ⟨578, true, (94429/1000000)⟩⟩, ⟨.polynomial 81, [48, 80, 1, 77, 102], ⟨17, false, (63109/125000)⟩⟩]
def state31 : List Endpoint := [⟨17, false, (63109/125000)⟩, ⟨578, true, (94429/1000000)⟩, ⟨57, true, (69639/500000)⟩, ⟨56, true, (77317/500000)⟩, ⟨149, true, (32521/250000)⟩, ⟨15, true, (45347/250000)⟩, ⟨139, true, (18449/125000)⟩, ⟨157, true, (66341/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨17, false, (63109/125000)⟩, ⟨578, true, (94429/1000000)⟩, ⟨57, true, (69639/500000)⟩, ⟨56, true, (77317/500000)⟩, ⟨149, true, (32521/250000)⟩, ⟨15, true, (45347/250000)⟩, ⟨157, true, (66341/500000)⟩, ⟨357, false, (11053/62500)⟩, ⟨349, true, (438743/1000000)⟩, ⟨358, true, (116773/1000000)⟩, ⟨138, true, (142581/1000000)⟩, ⟨38, true, (103427/1000000)⟩, ⟨14, true, (231339/1000000)⟩, ⟨589, true, (83193/200000)⟩, ⟨456, true, (33307/100000)⟩, ⟨145, true, (170773/500000)⟩, ⟨359, true, (130279/250000)⟩, ⟨135, true, (154219/250000)⟩, ⟨279, true, (372513/1000000)⟩, ⟨78, true, (236519/500000)⟩, ⟨58, true, (696067/1000000)⟩, ⟨48, true, (444359/1000000)⟩, ⟨45, true, (80647/200000)⟩, ⟨13, true, (152737/500000)⟩, ⟨17, true, (158543/1000000)⟩, ⟨678, true, (10589/40000)⟩, ⟨179, true, (50141/500000)⟩, ⟨378, true, (108411/1000000)⟩, ⟨67, true, (115313/1000000)⟩, ⟨147, false, (173529/1000000)⟩, ⟨78, false, (307751/500000)⟩, ⟨47, false, (344841/1000000)⟩, ⟨37, false, (312887/500000)⟩, ⟨368, true, (101977/1000000)⟩, ⟨16, true, (59737/500000)⟩, ⟨127, false, (644813/1000000)⟩, ⟨79, true, (196339/1000000)⟩, ⟨356, false, (73149/125000)⟩, ⟨478, true, (25283/200000)⟩, ⟨169, true, (50519/500000)⟩, ⟨134, false, (661733/1000000)⟩, ⟨679, true, (186513/1000000)⟩, ⟨356, true, (115053/250000)⟩, ⟨235, true, (57107/100000)⟩, ⟨89, true, (378119/1000000)⟩, ⟨59, false, (549793/1000000)⟩, ⟨39, true, (92807/250000)⟩, ⟨789, true, (10037/50000)⟩, ⟨59, true, (8179/40000)⟩, ⟨157, false, (36991/200000)⟩, ⟨278, false, (300489/500000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨258, false, (5124759929/6250000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 25, 27, 28, 29, 31, 33, 34, 39, 40, 41, 44, 47, 49, 50, 51, 52, 53, 54, 56, 58, 60, 63, 64, 66, 67, 68, 69, 71, 73, 74, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 120, 121, 122] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 82, [2, 67, 36, 69, 51], ⟨47, true, (90871/500000)⟩⟩, ⟨.polynomial 82, [32, 52, 3, 68, 70], ⟨79, false, (497529/1000000)⟩⟩, ⟨.polynomial 120, [52, 53, 80, 49, 20], ⟨578, false, (113477/500000)⟩⟩, ⟨.polynomial 23, [72, 29, 70, 9, 54], ⟨147, true, (126153/1000000)⟩⟩, ⟨.polynomial 23, [73, 30, 71, 10, 33], ⟨579, true, (124853/1000000)⟩⟩, ⟨.polynomial 83, [74, 46, 72, 70, 56], ⟨467, true, (473/3125)⟩⟩, ⟨.polynomial 121, [52, 72, 88, 22, 51], ⟨139, true, (4717/31250)⟩⟩, ⟨.polynomial 122, [89, 20, 51, 73, 52], ⟨189, true, (67161/500000)⟩⟩]
def state32 : List Endpoint := [⟨189, true, (67161/500000)⟩, ⟨139, true, (4717/31250)⟩, ⟨467, true, (473/3125)⟩, ⟨579, true, (124853/1000000)⟩, ⟨147, true, (126153/1000000)⟩, ⟨578, false, (113477/500000)⟩, ⟨79, false, (497529/1000000)⟩, ⟨47, true, (90871/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 123, [51, 89, 17, 92, 88, 11, 64], ⟨36, true, (95553/1000000)⟩⟩, ⟨.polynomial 124, [83, 43, 24, 0, 26, 92, 49], ⟨56, true, (80609/500000)⟩⟩, ⟨.polynomial 84, [14, 1, 3, 93, 18, 44, 50], ⟨69, true, (119211/1000000)⟩⟩, ⟨.polynomial 125, [81, 30, 44, 35, 21, 39, 43], ⟨168, true, (122411/1000000)⟩⟩, ⟨.polynomial 126, [81, 5, 7, 85, 79, 29, 65], ⟨137, true, (15863/40000)⟩⟩, ⟨.polynomial 88, [35, 46, 81, 4, 34, 55, 74], ⟨346, true, (72829/250000)⟩⟩, ⟨.polynomial 31, [57, 10, 85, 93, 92, 87, 68], ⟨237, true, (406343/1000000)⟩⟩, ⟨.polynomial 33, [32, 98, 20, 1, 38, 29, 78], ⟨146, true, (246343/1000000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (246343/1000000)⟩, ⟨237, true, (406343/1000000)⟩, ⟨346, true, (72829/250000)⟩, ⟨137, true, (15863/40000)⟩, ⟨168, true, (122411/1000000)⟩, ⟨69, true, (119211/1000000)⟩, ⟨56, true, (80609/500000)⟩, ⟨36, true, (95553/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 127, [32, 99, 64, 2, 62, 30, 79], ⟨469, true, (269263/1000000)⟩⟩, ⟨.polynomial 35, [22, 84, 83, 16, 99, 86, 46], ⟨59, true, (48891/200000)⟩⟩, ⟨.polynomial 36, [38, 85, 62, 87, 0, 56, 70], ⟨47, true, (24041/125000)⟩⟩, ⟨.polynomial 128, [61, 40, 9, 91, 10, 87, 82], ⟨468, true, (33179/125000)⟩⟩, ⟨.polynomial 129, [62, 87, 85, 28, 91, 3, 73], ⟨367, true, (18981/62500)⟩⟩, ⟨.polynomial 38, [91, 16, 60, 92, 14, 86, 70], ⟨369, true, (94741/500000)⟩⟩, ⟨.polynomial 90, [6, 17, 61, 91, 26, 87, 71], ⟨469, true, (141253/500000)⟩⟩, ⟨.polynomial 91, [11, 18, 15, 88, 62, 24, 72], ⟨689, true, (100879/500000)⟩⟩]
def state34 : List Endpoint := [⟨689, true, (100879/500000)⟩, ⟨469, true, (141253/500000)⟩, ⟨369, true, (94741/500000)⟩, ⟨367, true, (18981/62500)⟩, ⟨468, true, (33179/125000)⟩, ⟨47, true, (24041/125000)⟩, ⟨59, true, (48891/200000)⟩, ⟨469, true, (269263/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [41, 52, 29, 3, 47, 89, 87], ⟨167, true, (179717/1000000)⟩⟩, ⟨.polynomial 94, [47, 51, 30, 92, 37, 20, 79], ⟨79, true, (197851/1000000)⟩⟩, ⟨.polynomial 95, [94, 0, 46, 93, 47, 21, 88], ⟨789, true, (27659/125000)⟩⟩, ⟨.polynomial 42, [101, 53, 44, 94, 100, 22, 81], ⟨379, true, (325579/1000000)⟩⟩, ⟨.polynomial 96, [19, 111, 14], ⟨34, true, (479869/1000000)⟩⟩, ⟨.polynomial 43, [20, 19, 71], ⟨35, true, (716983/1000000)⟩⟩, ⟨.polynomial 130, [21, 64, 100], ⟨13, true, (308027/1000000)⟩⟩, ⟨.polynomial 44, [63, 59, 10], ⟨36, false, (41353/200000)⟩⟩]
def state35 : List Endpoint := [⟨36, false, (41353/200000)⟩, ⟨13, true, (308027/1000000)⟩, ⟨35, true, (716983/1000000)⟩, ⟨34, true, (479869/1000000)⟩, ⟨379, true, (325579/1000000)⟩, ⟨789, true, (27659/125000)⟩, ⟨79, true, (197851/1000000)⟩, ⟨167, true, (179717/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨36, false, (41353/200000)⟩, ⟨13, true, (308027/1000000)⟩, ⟨35, true, (716983/1000000)⟩, ⟨34, true, (479869/1000000)⟩, ⟨379, true, (325579/1000000)⟩, ⟨789, true, (27659/125000)⟩, ⟨167, true, (179717/1000000)⟩, ⟨689, true, (100879/500000)⟩, ⟨469, true, (141253/500000)⟩, ⟨369, true, (94741/500000)⟩, ⟨367, true, (18981/62500)⟩, ⟨468, true, (33179/125000)⟩, ⟨47, true, (24041/125000)⟩, ⟨59, true, (48891/200000)⟩, ⟨146, true, (246343/1000000)⟩, ⟨237, true, (406343/1000000)⟩, ⟨346, true, (72829/250000)⟩, ⟨137, true, (15863/40000)⟩, ⟨168, true, (122411/1000000)⟩, ⟨69, true, (119211/1000000)⟩, ⟨56, true, (80609/500000)⟩, ⟨36, true, (95553/1000000)⟩, ⟨139, true, (4717/31250)⟩, ⟨467, true, (473/3125)⟩, ⟨579, true, (124853/1000000)⟩, ⟨147, true, (126153/1000000)⟩, ⟨578, false, (113477/500000)⟩, ⟨79, false, (497529/1000000)⟩, ⟨17, false, (63109/125000)⟩, ⟨578, true, (94429/1000000)⟩, ⟨57, true, (69639/500000)⟩, ⟨149, true, (32521/250000)⟩, ⟨15, true, (45347/250000)⟩, ⟨157, true, (66341/500000)⟩, ⟨357, false, (11053/62500)⟩, ⟨358, true, (116773/1000000)⟩, ⟨138, true, (142581/1000000)⟩, ⟨38, true, (103427/1000000)⟩, ⟨78, true, (236519/500000)⟩, ⟨678, true, (10589/40000)⟩, ⟨378, true, (108411/1000000)⟩, ⟨67, true, (115313/1000000)⟩, ⟨78, false, (307751/500000)⟩, ⟨37, false, (312887/500000)⟩, ⟨127, false, (644813/1000000)⟩, ⟨356, false, (73149/125000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 37, 38, 39, 41, 42, 43, 51, 57, 59, 60, 62, 64, 67, 69, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [21, 41, 10], ⟨37, true, (257281/500000)⟩⟩, ⟨.polynomial 45, [22, 20, 10], ⟨39, true, (202123/500000)⟩⟩, ⟨.polynomial 131, [45, 29, 6], ⟨39, false, (199431/250000)⟩⟩, ⟨.polynomial 47, [80, 78, 14], ⟨48, true, (56429/125000)⟩⟩, ⟨.polynomial 97, [34, 32, 50], ⟨15, false, (550549/1000000)⟩⟩, ⟨.polynomial 132, [35, 43, 34], ⟨58, true, (141349/200000)⟩⟩, ⟨.polynomial 98, [36, 33, 53], ⟨59, false, (529991/1000000)⟩⟩, ⟨.polynomial 99, [82, 26, 14], ⟨89, true, (413969/1000000)⟩⟩]
def state36 : List Endpoint := [⟨89, true, (413969/1000000)⟩, ⟨59, false, (529991/1000000)⟩, ⟨58, true, (141349/200000)⟩, ⟨15, false, (550549/1000000)⟩, ⟨48, true, (56429/125000)⟩, ⟨39, false, (199431/250000)⟩, ⟨39, true, (202123/500000)⟩, ⟨37, true, (257281/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 49, [23, 80, 74], ⟨235, true, (592343/1000000)⟩⟩, ⟨.polynomial 100, [81, 53, 55], ⟨125, false, (11512/15625)⟩⟩, ⟨.polynomial 102, [76, 27, 43], ⟨135, true, (622257/1000000)⟩⟩, ⟨.polynomial 52, [77, 21, 71], ⟨356, true, (15303/31250)⟩⟩, ⟨.polynomial 53, [78, 16, 36], ⟨359, true, (67929/125000)⟩⟩, ⟨.polynomial 54, [77, 38, 46], ⟨145, true, (70367/200000)⟩⟩, ⟨.polynomial 103, [78, 37, 74], ⟨456, true, (4217/12500)⟩⟩, ⟨.polynomial 55, [79, 77, 39], ⟨459, true, (310853/1000000)⟩⟩]
def state37 : List Endpoint := [⟨459, true, (310853/1000000)⟩, ⟨456, true, (4217/12500)⟩, ⟨145, true, (70367/200000)⟩, ⟨359, true, (67929/125000)⟩, ⟨356, true, (15303/31250)⟩, ⟨135, true, (622257/1000000)⟩, ⟨125, false, (11512/15625)⟩, ⟨235, true, (592343/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 105, [76, 45, 55], ⟨568, true, (226077/500000)⟩⟩, ⟨.polynomial 133, [2, 62], ⟨345, true, (72189/500000)⟩⟩, ⟨.polynomial 61, [4], ⟨134, false, (129633/200000)⟩⟩, ⟨.polynomial 134, [1], ⟨135, false, (427811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 36, 97, 41, 52, 9, 6], ⟨156, true, (257329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [80, 37, 98, 42, 34, 8, 5], ⟨569, true, (289723/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 10, 42, 43, 18, 89, 85], ⟨468, true, (297/1000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [81, 89, 53, 22, 19, 90, 86], ⟨478, true, (65871/500000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (65871/500000)⟩, ⟨468, true, (297/1000)⟩, ⟨569, true, (289723/1000000)⟩, ⟨156, true, (257329/1000000)⟩, ⟨135, false, (427811/500000)⟩, ⟨134, false, (129633/200000)⟩, ⟨345, true, (72189/500000)⟩, ⟨568, true, (226077/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [82, 90, 54, 23, 18, 59], ⟨578, true, (95293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 91, 55, 24, 101, 47, 86], ⟨179, true, (102379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [69, 36, 67, 47, 63, 68], ⟨68, false, (184313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [70, 37, 68, 48, 103, 49, 1], ⟨169, true, (105109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 11, 103, 48, 108, 19, 102], ⟨236, true, (29231/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [71, 68, 104, 70, 28, 66], ⟨36, true, (777/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [72, 69, 105, 71, 88, 64, 65], ⟨356, false, (11481/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [73, 70, 106, 72, 87, 57], ⟨568, false, (122451/200000)⟩⟩]
def state39 : List Endpoint := [⟨568, false, (122451/200000)⟩, ⟨356, false, (11481/20000)⟩, ⟨36, true, (777/8000)⟩, ⟨236, true, (29231/200000)⟩, ⟨169, true, (105109/1000000)⟩, ⟨68, false, (184313/1000000)⟩, ⟨179, true, (102379/1000000)⟩, ⟨578, true, (95293/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [86, 98, 104, 47, 85, 22], ⟨127, false, (631811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [85, 42, 102, 4, 112, 34, 109], ⟨16, true, (30043/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [1, 40, 104, 105, 108, 70, 74], ⟨368, true, (51283/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [4, 95, 45, 101, 93, 35], ⟨37, false, (615119/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [5, 96, 46, 102, 39, 93, 113], ⟨47, false, (330657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [6, 97, 47, 103, 39, 57], ⟨57, true, (71137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [7, 98, 48, 104, 75, 94, 11], ⟨78, false, (24147/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,9, true⟩, [8, 99, 49, 105, 37, 52, 58], ⟨79, true, (231647/1000000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (231647/1000000)⟩, ⟨78, false, (24147/40000)⟩, ⟨57, true, (71137/500000)⟩, ⟨47, false, (330657/1000000)⟩, ⟨37, false, (615119/1000000)⟩, ⟨368, true, (51283/500000)⟩, ⟨16, true, (30043/250000)⟩, ⟨127, false, (631811/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨79, true, (231647/1000000)⟩, ⟨78, false, (24147/40000)⟩, ⟨57, true, (71137/500000)⟩, ⟨47, false, (330657/1000000)⟩, ⟨37, false, (615119/1000000)⟩, ⟨368, true, (51283/500000)⟩, ⟨16, true, (30043/250000)⟩, ⟨568, false, (122451/200000)⟩, ⟨356, false, (11481/20000)⟩, ⟨36, true, (777/8000)⟩, ⟨236, true, (29231/200000)⟩, ⟨169, true, (105109/1000000)⟩, ⟨578, true, (95293/1000000)⟩, ⟨478, true, (65871/500000)⟩, ⟨468, true, (297/1000)⟩, ⟨569, true, (289723/1000000)⟩, ⟨156, true, (257329/1000000)⟩, ⟨135, false, (427811/500000)⟩, ⟨134, false, (129633/200000)⟩, ⟨345, true, (72189/500000)⟩, ⟨568, true, (226077/500000)⟩, ⟨456, true, (4217/12500)⟩, ⟨359, true, (67929/125000)⟩, ⟨356, true, (15303/31250)⟩, ⟨135, true, (622257/1000000)⟩, ⟨235, true, (592343/1000000)⟩, ⟨89, true, (413969/1000000)⟩, ⟨59, false, (529991/1000000)⟩, ⟨58, true, (141349/200000)⟩, ⟨15, false, (550549/1000000)⟩, ⟨48, true, (56429/125000)⟩, ⟨39, false, (199431/250000)⟩, ⟨37, true, (257281/500000)⟩, ⟨379, true, (325579/1000000)⟩, ⟨789, true, (27659/125000)⟩, ⟨689, true, (100879/500000)⟩, ⟨469, true, (141253/500000)⟩, ⟨369, true, (94741/500000)⟩, ⟨367, true, (18981/62500)⟩, ⟨47, true, (24041/125000)⟩, ⟨59, true, (48891/200000)⟩, ⟨146, true, (246343/1000000)⟩, ⟨346, true, (72829/250000)⟩, ⟨168, true, (122411/1000000)⟩, ⟨69, true, (119211/1000000)⟩, ⟨56, true, (80609/500000)⟩, ⟨139, true, (4717/31250)⟩, ⟨147, true, (126153/1000000)⟩, ⟨149, true, (32521/250000)⟩, ⟨358, true, (116773/1000000)⟩, ⟨138, true, (142581/1000000)⟩, ⟨38, true, (103427/1000000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨359, false, (735953/1000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨35, false, (215101/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 44, 45, 47, 48, 49, 50, 52, 53, 54, 56, 58, 59, 60, 62, 65, 71, 75, 76, 77, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [8, 63, 38, 69, 17, 68], ⟨137, false, (563323/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [9, 64, 39, 70, 9], ⟨367, false, (7761/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [10, 65, 40, 71, 59, 39], ⟨379, false, (466797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [11, 66, 41, 72, 74, 59, 44], ⟨147, false, (163139/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 67, 42, 73, 28, 20], ⟨157, true, (71249/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [13, 68, 43, 74, 27, 20], ⟨579, true, (2109/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [14, 69, 44, 75, 52, 70, 17], ⟨179, true, (104349/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 2, 54, 74, 87, 52, 13], ⟨67, true, (23711/200000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (23711/200000)⟩, ⟨179, true, (104349/1000000)⟩, ⟨579, true, (2109/15625)⟩, ⟨157, true, (71249/500000)⟩, ⟨147, false, (163139/1000000)⟩, ⟨379, false, (466797/1000000)⟩, ⟨367, false, (7761/20000)⟩, ⟨137, false, (563323/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [64, 3, 55, 75, 78, 57, 58], ⟨378, true, (110469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [64, 3, 74, 76, 39, 37, 35], ⟨78, true, (100843/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [65, 4, 75, 77, 81, 34, 56], ⟨137, true, (26841/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [66, 5, 76, 78, 53, 34, 48], ⟨367, true, (305949/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,6, true⟩, [67, 6, 77, 79, 33, 48], ⟨467, true, (20143/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [68, 7, 78, 80, 54, 29, 24], ⟨167, true, (12373/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [69, 8, 79, 81, 28, 34, 49], ⟨678, true, (302787/1000000)⟩⟩, ⟨.polynomial 65, [96, 7, 88], ⟨27, true, (60911/200000)⟩⟩]
def state42 : List Endpoint := [⟨27, true, (60911/200000)⟩, ⟨678, true, (302787/1000000)⟩, ⟨167, true, (12373/62500)⟩, ⟨467, true, (20143/125000)⟩, ⟨367, true, (305949/1000000)⟩, ⟨137, true, (26841/62500)⟩, ⟨78, true, (100843/200000)⟩, ⟨378, true, (110469/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [48, 18, 85], ⟨35, true, (187459/250000)⟩⟩, ⟨.polynomial 66, [26, 23, 85], ⟨13, true, (310297/1000000)⟩⟩, ⟨.polynomial 107, [27, 10, 6], ⟨37, true, (521629/1000000)⟩⟩, ⟨.polynomial 135, [28, 63, 56], ⟨39, true, (202909/500000)⟩⟩, ⟨.polynomial 67, [59, 22, 87], ⟨45, true, (213801/500000)⟩⟩, ⟨.polynomial 68, [101, 99, 35], ⟨48, true, (483/1000)⟩⟩, ⟨.polynomial 108, [24, 12, 34], ⟨58, true, (370891/500000)⟩⟩, ⟨.polynomial 69, [29, 101, 66], ⟨18, true, (335583/1000000)⟩⟩]
def state43 : List Endpoint := [⟨18, true, (335583/1000000)⟩, ⟨58, true, (370891/500000)⟩, ⟨48, true, (483/1000)⟩, ⟨45, true, (213801/500000)⟩, ⟨39, true, (202909/500000)⟩, ⟨37, true, (521629/1000000)⟩, ⟨13, true, (310297/1000000)⟩, ⟨35, true, (187459/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 109, [16, 102, 9], ⟨78, true, (257171/500000)⟩⟩, ⟨.polynomial 109, [26, 17, 103], ⟨678, false, (9803/25000)⟩⟩, ⟨.polynomial 70, [36, 100, 94], ⟨123, true, (66431/200000)⟩⟩, ⟨.polynomial 1, [96, 16, 22], ⟨135, true, (332477/500000)⟩⟩, ⟨.polynomial 136, [97, 16, 91], ⟨356, true, (491949/1000000)⟩⟩, ⟨.polynomial 111, [98, 62, 23], ⟨359, true, (110711/200000)⟩⟩, ⟨.polynomial 2, [97, 77, 25], ⟨145, true, (361651/1000000)⟩⟩, ⟨.polynomial 72, [98, 18, 94], ⟨456, true, (43393/125000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (43393/125000)⟩, ⟨145, true, (361651/1000000)⟩, ⟨359, true, (110711/200000)⟩, ⟨356, true, (491949/1000000)⟩, ⟨135, true, (332477/500000)⟩, ⟨123, true, (66431/200000)⟩, ⟨678, false, (9803/25000)⟩, ⟨78, true, (257171/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (43393/125000)⟩, ⟨145, true, (361651/1000000)⟩, ⟨359, true, (110711/200000)⟩, ⟨356, true, (491949/1000000)⟩, ⟨135, true, (332477/500000)⟩, ⟨123, true, (66431/200000)⟩, ⟨678, false, (9803/25000)⟩, ⟨78, true, (257171/500000)⟩, ⟨18, true, (335583/1000000)⟩, ⟨58, true, (370891/500000)⟩, ⟨48, true, (483/1000)⟩, ⟨45, true, (213801/500000)⟩, ⟨39, true, (202909/500000)⟩, ⟨37, true, (521629/1000000)⟩, ⟨13, true, (310297/1000000)⟩, ⟨35, true, (187459/250000)⟩, ⟨27, true, (60911/200000)⟩, ⟨678, true, (302787/1000000)⟩, ⟨167, true, (12373/62500)⟩, ⟨137, true, (26841/62500)⟩, ⟨378, true, (110469/1000000)⟩, ⟨67, true, (23711/200000)⟩, ⟨179, true, (104349/1000000)⟩, ⟨579, true, (2109/15625)⟩, ⟨147, false, (163139/1000000)⟩, ⟨379, false, (466797/1000000)⟩, ⟨367, false, (7761/20000)⟩, ⟨137, false, (563323/1000000)⟩, ⟨79, true, (231647/1000000)⟩, ⟨78, false, (24147/40000)⟩, ⟨47, false, (330657/1000000)⟩, ⟨37, false, (615119/1000000)⟩, ⟨368, true, (51283/500000)⟩, ⟨16, true, (30043/250000)⟩, ⟨568, false, (122451/200000)⟩, ⟨356, false, (11481/20000)⟩, ⟨169, true, (105109/1000000)⟩, ⟨578, true, (95293/1000000)⟩, ⟨478, true, (65871/500000)⟩, ⟨134, false, (129633/200000)⟩, ⟨345, true, (72189/500000)⟩, ⟨235, true, (592343/1000000)⟩, ⟨89, true, (413969/1000000)⟩, ⟨59, false, (529991/1000000)⟩, ⟨15, false, (550549/1000000)⟩, ⟨39, false, (199431/250000)⟩, ⟨789, true, (27659/125000)⟩, ⟨59, true, (48891/200000)⟩, ⟨146, true, (246343/1000000)⟩, ⟨149, true, (32521/250000)⟩, ⟨358, true, (116773/1000000)⟩, ⟨38, true, (103427/1000000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨35, false, (215101/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 43, 44, 45, 50, 51, 57, 58, 59, 61, 63, 66, 72, 73, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 112, 114, 115] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [66, 64, 23], ⟨459, true, (20061/62500)⟩⟩, ⟨.polynomial 74, [63, 38, 18], ⟨568, true, (12277/25000)⟩⟩, ⟨.polynomial 112, [39, 25, 48], ⟨589, true, (451541/1000000)⟩⟩, ⟨.polynomial 5, [18, 79, 17, 50, 48], ⟨15, true, (22813/125000)⟩⟩, ⟨.polynomial 137, [17, 79, 55, 25, 33], ⟨36, true, (1573/15625)⟩⟩, ⟨.polynomial 114, [16, 13, 15, 1, 65], ⟨14, true, (265149/1000000)⟩⟩, ⟨.polynomial 7, [85, 56, 21, 80, 64], ⟨38, true, (10951/100000)⟩⟩, ⟨.polynomial 8, [12, 76, 81, 77, 66], ⟨138, true, (71471/500000)⟩⟩]
def state45 : List Endpoint := [⟨138, true, (71471/500000)⟩, ⟨38, true, (10951/100000)⟩, ⟨14, true, (265149/1000000)⟩, ⟨36, true, (1573/15625)⟩, ⟨15, true, (22813/125000)⟩, ⟨589, true, (451541/1000000)⟩, ⟨568, true, (12277/25000)⟩, ⟨459, true, (20061/62500)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 115, [48, 0, 77, 12, 47], ⟨358, true, (127249/1000000)⟩⟩, ⟨.polynomial 75, [49, 58, 79, 8, 65], ⟨349, true, (458947/1000000)⟩⟩, ⟨.polynomial 138, [10, 59, 9, 58, 66], ⟨469, true, (285169/1000000)⟩⟩, ⟨.polynomial 76, [12, 75, 77, 60, 66], ⟨147, true, (63917/500000)⟩⟩, ⟨.polynomial 76, [67, 36, 13, 76, 78], ⟨149, false, (265889/1000000)⟩⟩, ⟨.polynomial 139, [13, 77, 79, 2, 68], ⟨467, true, (164379/1000000)⟩⟩, ⟨.polynomial 140, [17, 79, 5, 14, 48], ⟨345, true, (47/320)⟩⟩, ⟨.polynomial 19, [29, 78, 91, 19, 59], ⟨139, true, (164741/1000000)⟩⟩]
def state46 : List Endpoint := [⟨139, true, (164741/1000000)⟩, ⟨345, true, (47/320)⟩, ⟨467, true, (164379/1000000)⟩, ⟨149, false, (265889/1000000)⟩, ⟨147, true, (63917/500000)⟩, ⟨469, true, (285169/1000000)⟩, ⟨349, true, (458947/1000000)⟩, ⟨358, true, (127249/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 79, [10, 79, 92, 17, 3], ⟨15, true, (43847/200000)⟩⟩, ⟨.polynomial 80, [87, 39, 1, 5, 44], ⟨149, true, (141927/1000000)⟩⟩, ⟨.polynomial 117, [13, 80, 39, 21, 44], ⟨56, true, (21803/125000)⟩⟩, ⟨.polynomial 141, [0, 51, 94, 22, 53], ⟨36, true, (20789/200000)⟩⟩, ⟨.polynomial 118, [33, 82, 41, 88, 46], ⟨57, true, (76713/500000)⟩⟩, ⟨.polynomial 119, [0, 41, 28, 89, 52], ⟨578, true, (105317/1000000)⟩⟩, ⟨.polynomial 82, [1, 86, 50, 88, 75], ⟨47, true, (208523/1000000)⟩⟩, ⟨.polynomial 82, [53, 76, 2, 87, 89], ⟨79, false, (114297/250000)⟩⟩]
def state47 : List Endpoint := [⟨79, false, (114297/250000)⟩, ⟨47, true, (208523/1000000)⟩, ⟨578, true, (105317/1000000)⟩, ⟨57, true, (76713/500000)⟩, ⟨36, true, (20789/200000)⟩, ⟨56, true, (21803/125000)⟩, ⟨149, true, (141927/1000000)⟩, ⟨15, true, (43847/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨79, false, (114297/250000)⟩, ⟨47, true, (208523/1000000)⟩, ⟨578, true, (105317/1000000)⟩, ⟨36, true, (20789/200000)⟩, ⟨149, true, (141927/1000000)⟩, ⟨15, true, (43847/200000)⟩, ⟨345, true, (47/320)⟩, ⟨467, true, (164379/1000000)⟩, ⟨349, true, (458947/1000000)⟩, ⟨358, true, (127249/1000000)⟩, ⟨138, true, (71471/500000)⟩, ⟨38, true, (10951/100000)⟩, ⟨589, true, (451541/1000000)⟩, ⟨568, true, (12277/25000)⟩, ⟨456, true, (43393/125000)⟩, ⟨145, true, (361651/1000000)⟩, ⟨359, true, (110711/200000)⟩, ⟨356, true, (491949/1000000)⟩, ⟨135, true, (332477/500000)⟩, ⟨678, false, (9803/25000)⟩, ⟨78, true, (257171/500000)⟩, ⟨58, true, (370891/500000)⟩, ⟨48, true, (483/1000)⟩, ⟨45, true, (213801/500000)⟩, ⟨39, true, (202909/500000)⟩, ⟨37, true, (521629/1000000)⟩, ⟨13, true, (310297/1000000)⟩, ⟨27, true, (60911/200000)⟩, ⟨167, true, (12373/62500)⟩, ⟨137, true, (26841/62500)⟩, ⟨67, true, (23711/200000)⟩, ⟨179, true, (104349/1000000)⟩, ⟨147, false, (163139/1000000)⟩, ⟨379, false, (466797/1000000)⟩, ⟨367, false, (7761/20000)⟩, ⟨78, false, (24147/40000)⟩, ⟨37, false, (615119/1000000)⟩, ⟨368, true, (51283/500000)⟩, ⟨16, true, (30043/250000)⟩, ⟨356, false, (11481/20000)⟩, ⟨169, true, (105109/1000000)⟩, ⟨478, true, (65871/500000)⟩, ⟨134, false, (129633/200000)⟩, ⟨235, true, (592343/1000000)⟩, ⟨89, true, (413969/1000000)⟩, ⟨59, false, (529991/1000000)⟩, ⟨59, true, (48891/200000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨589, false, (340048087353/500000000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨35, false, (215101/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 4, 6, 7, 9, 10, 14, 15, 16, 17, 21, 22, 24, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 40, 42, 43, 45, 46, 48, 49, 50, 53, 55, 56, 57, 59, 60, 62, 63, 65, 66, 67, 71, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 142, [30, 2, 20, 55, 19], ⟨57, true, (153829/1000000)⟩⟩, ⟨.polynomial 143, [34, 33, 30, 58, 32], ⟨347, false, (173521/500000)⟩⟩, ⟨.polynomial 144, [63, 30, 31, 57, 49], ⟨367, true, (78871/250000)⟩⟩, ⟨.polynomial 144, [64, 31, 32, 58, 37], ⟨157, true, (4699/31250)⟩⟩, ⟨.polynomial 144, [38, 51, 33, 59, 65], ⟨167, false, (85571/250000)⟩⟩, ⟨.polynomial 23, [64, 36, 62, 1, 53], ⟨147, true, (137933/1000000)⟩⟩, ⟨.polynomial 23, [65, 37, 63, 2, 38], ⟨579, true, (29041/200000)⟩⟩, ⟨.polynomial 121, [31, 63, 76, 23, 52], ⟨139, true, (33669/200000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (33669/200000)⟩, ⟨579, true, (29041/200000)⟩, ⟨147, true, (137933/1000000)⟩, ⟨167, false, (85571/250000)⟩, ⟨157, true, (4699/31250)⟩, ⟨367, true, (78871/250000)⟩, ⟨347, false, (173521/500000)⟩, ⟨57, true, (153829/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 122, [77, 20, 52, 64, 53], ⟨189, true, (243/1600)⟩⟩, ⟨.polynomial 145, [64, 35, 6, 14, 70, 47, 48], ⟨17, true, (7609/40000)⟩⟩, ⟨.polynomial 124, [16, 48, 25, 13, 28, 80, 52], ⟨56, true, (180637/1000000)⟩⟩, ⟨.polynomial 84, [15, 14, 3, 81, 19, 49, 53], ⟨69, true, (26401/200000)⟩⟩, ⟨.polynomial 146, [71, 0, 5, 82, 69, 1, 62], ⟨67, true, (7439/62500)⟩⟩, ⟨.polynomial 147, [71, 38, 22, 14, 75, 12, 48], ⟨345, true, (148013/1000000)⟩⟩, ⟨.polynomial 125, [74, 34, 51, 4, 24, 1, 50], ⟨168, true, (6857/50000)⟩⟩, ⟨.polynomial 148, [46, 1, 72, 33, 19, 76, 47], ⟨359, true, (554649/1000000)⟩⟩]
def state49 : List Endpoint := [⟨359, true, (554649/1000000)⟩, ⟨168, true, (6857/50000)⟩, ⟨345, true, (148013/1000000)⟩, ⟨67, true, (7439/62500)⟩, ⟨69, true, (26401/200000)⟩, ⟨56, true, (180637/1000000)⟩, ⟨17, true, (7609/40000)⟩, ⟨189, true, (243/1600)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 126, [75, 8, 9, 79, 73, 34, 66], ⟨137, true, (89141/200000)⟩⟩, ⟨.polynomial 88, [40, 54, 75, 20, 39, 34, 70], ⟨346, true, (333243/1000000)⟩⟩, ⟨.polynomial 31, [61, 12, 79, 84, 83, 81, 69], ⟨237, true, (214261/500000)⟩⟩, ⟨.polynomial 33, [37, 89, 24, 1, 45, 33, 73], ⟨146, true, (14099/50000)⟩⟩, ⟨.polynomial 127, [4, 90, 66, 2, 44, 34, 74], ⟨469, true, (63673/200000)⟩⟩, ⟨.polynomial 35, [26, 78, 77, 22, 90, 80, 53], ⟨59, true, (148433/500000)⟩⟩, ⟨.polynomial 36, [43, 79, 66, 81, 0, 63, 71], ⟨47, true, (215549/1000000)⟩⟩, ⟨.polynomial 128, [40, 45, 12, 85, 26, 81, 77], ⟨468, true, (153461/500000)⟩⟩]
def state50 : List Endpoint := [⟨468, true, (153461/500000)⟩, ⟨47, true, (215549/1000000)⟩, ⟨59, true, (148433/500000)⟩, ⟨469, true, (63673/200000)⟩, ⟨146, true, (14099/50000)⟩, ⟨237, true, (214261/500000)⟩, ⟨346, true, (333243/1000000)⟩, ⟨137, true, (89141/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨468, true, (153461/500000)⟩, ⟨47, true, (215549/1000000)⟩, ⟨59, true, (148433/500000)⟩, ⟨469, true, (63673/200000)⟩, ⟨146, true, (14099/50000)⟩, ⟨237, true, (214261/500000)⟩, ⟨346, true, (333243/1000000)⟩, ⟨137, true, (89141/200000)⟩, ⟨168, true, (6857/50000)⟩, ⟨67, true, (7439/62500)⟩, ⟨69, true, (26401/200000)⟩, ⟨56, true, (180637/1000000)⟩, ⟨189, true, (243/1600)⟩, ⟨139, true, (33669/200000)⟩, ⟨579, true, (29041/200000)⟩, ⟨147, true, (137933/1000000)⟩, ⟨167, false, (85571/250000)⟩, ⟨157, true, (4699/31250)⟩, ⟨347, false, (173521/500000)⟩, ⟨57, true, (153829/1000000)⟩, ⟨79, false, (114297/250000)⟩, ⟨578, true, (105317/1000000)⟩, ⟨36, true, (20789/200000)⟩, ⟨15, true, (43847/200000)⟩, ⟨467, true, (164379/1000000)⟩, ⟨349, true, (458947/1000000)⟩, ⟨358, true, (127249/1000000)⟩, ⟨38, true, (10951/100000)⟩, ⟨568, true, (12277/25000)⟩, ⟨356, true, (491949/1000000)⟩, ⟨135, true, (332477/500000)⟩, ⟨678, false, (9803/25000)⟩, ⟨78, true, (257171/500000)⟩, ⟨27, true, (60911/200000)⟩, ⟨179, true, (104349/1000000)⟩, ⟨37, false, (615119/1000000)⟩, ⟨16, true, (30043/250000)⟩, ⟨356, false, (11481/20000)⟩, ⟨169, true, (105109/1000000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨35, false, (215101/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 29, 31, 32, 33, 35, 37, 41, 42, 43, 44, 51, 55, 60, 62, 63, 64, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 129, [29, 48, 46, 25, 52, 3, 41], ⟨367, true, (82491/250000)⟩⟩, ⟨.polynomial 38, [52, 15, 39, 53, 14, 47, 40], ⟨369, true, (13157/62500)⟩⟩, ⟨.polynomial 91, [10, 16, 14, 48, 40, 23, 41], ⟨689, true, (243883/1000000)⟩⟩, ⟨.polynomial 149, [52, 2, 29, 27, 56, 49, 34], ⟨345, true, (76829/500000)⟩⟩, ⟨.polynomial 93, [54, 1, 18, 4, 52, 32, 45], ⟨678, true, (315643/1000000)⟩⟩, ⟨.polynomial 42, [1, 39, 35, 53, 59, 19, 47], ⟨379, true, (366881/1000000)⟩⟩, ⟨.polynomial 150, [39, 41, 11], ⟨23, true, (58979/500000)⟩⟩, ⟨.polynomial 96, [29, 67, 13], ⟨34, true, (132547/250000)⟩⟩]
def state51 : List Endpoint := [⟨34, true, (132547/250000)⟩, ⟨23, true, (58979/500000)⟩, ⟨379, true, (366881/1000000)⟩, ⟨678, true, (315643/1000000)⟩, ⟨345, true, (76829/500000)⟩, ⟨689, true, (243883/1000000)⟩, ⟨369, true, (13157/62500)⟩, ⟨367, true, (82491/250000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 151, [43, 9, 26], ⟨34, false, (186653/250000)⟩⟩, ⟨.polynomial 43, [31, 20, 38], ⟨35, true, (776531/1000000)⟩⟩, ⟨.polynomial 152, [55, 29, 62], ⟨37, false, (24543/40000)⟩⟩, ⟨.polynomial 130, [33, 47, 62], ⟨13, true, (317117/1000000)⟩⟩, ⟨.polynomial 44, [34, 21, 11], ⟨37, true, (552933/1000000)⟩⟩, ⟨.polynomial 45, [35, 23, 11], ⟨39, true, (223231/500000)⟩⟩, ⟨.polynomial 131, [3, 34, 8], ⟨39, false, (351941/500000)⟩⟩, ⟨.polynomial 47, [75, 73, 15], ⟨48, true, (246461/500000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (246461/500000)⟩, ⟨39, false, (351941/500000)⟩, ⟨39, true, (223231/500000)⟩, ⟨37, true, (552933/1000000)⟩, ⟨13, true, (317117/1000000)⟩, ⟨37, false, (24543/40000)⟩, ⟨35, true, (776531/1000000)⟩, ⟨34, false, (186653/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 132, [35, 48, 37], ⟨58, true, (48343/62500)⟩⟩, ⟨.polynomial 98, [36, 19, 57], ⟨79, true, (55791/200000)⟩⟩, ⟨.polynomial 99, [76, 28, 15], ⟨89, true, (58611/125000)⟩⟩, ⟨.polynomial 49, [24, 75, 71], ⟨235, true, (307261/500000)⟩⟩, ⟨.polynomial 102, [72, 27, 37], ⟨135, true, (689073/1000000)⟩⟩, ⟨.polynomial 52, [73, 20, 67], ⟨356, true, (128991/250000)⟩⟩, ⟨.polynomial 52, [59, 21, 68], ⟨357, false, (75543/500000)⟩⟩, ⟨.polynomial 53, [75, 17, 37], ⟨359, true, (302543/500000)⟩⟩]
def state53 : List Endpoint := [⟨359, true, (302543/500000)⟩, ⟨357, false, (75543/500000)⟩, ⟨356, true, (128991/250000)⟩, ⟨135, true, (689073/1000000)⟩, ⟨235, true, (307261/500000)⟩, ⟨89, true, (58611/125000)⟩, ⟨79, true, (55791/200000)⟩, ⟨58, true, (48343/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [74, 39, 41], ⟨145, true, (381301/1000000)⟩⟩, ⟨.polynomial 103, [75, 49, 71], ⟨456, true, (350379/1000000)⟩⟩, ⟨.polynomial 55, [76, 74, 40], ⟨459, true, (66241/200000)⟩⟩, ⟨.polynomial 153, [66, 73, 43], ⟨156, false, (434239/1000000)⟩⟩, ⟨.polynomial 105, [74, 49, 23], ⟨568, true, (12849/25000)⟩⟩, ⟨.polynomial 133, [3, 66], ⟨345, true, (76883/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [21, 36, 90, 52, 53, 9, 5], ⟨156, true, (150161/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [22, 37, 91, 53, 33, 7, 4], ⟨569, true, (340039/1000000)⟩⟩]
def state54 : List Endpoint := [⟨569, true, (340039/1000000)⟩, ⟨156, true, (150161/500000)⟩, ⟨345, true, (76883/500000)⟩, ⟨568, true, (12849/25000)⟩, ⟨156, false, (434239/1000000)⟩, ⟨459, true, (66241/200000)⟩, ⟨456, true, (350379/1000000)⟩, ⟨145, true, (381301/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨569, true, (340039/1000000)⟩, ⟨156, true, (150161/500000)⟩, ⟨345, true, (76883/500000)⟩, ⟨568, true, (12849/25000)⟩, ⟨156, false, (434239/1000000)⟩, ⟨359, true, (302543/500000)⟩, ⟨357, false, (75543/500000)⟩, ⟨356, true, (128991/250000)⟩, ⟨135, true, (689073/1000000)⟩, ⟨235, true, (307261/500000)⟩, ⟨89, true, (58611/125000)⟩, ⟨79, true, (55791/200000)⟩, ⟨58, true, (48343/62500)⟩, ⟨48, true, (246461/500000)⟩, ⟨39, false, (351941/500000)⟩, ⟨39, true, (223231/500000)⟩, ⟨37, true, (552933/1000000)⟩, ⟨13, true, (317117/1000000)⟩, ⟨37, false, (24543/40000)⟩, ⟨35, true, (776531/1000000)⟩, ⟨34, true, (132547/250000)⟩, ⟨23, true, (58979/500000)⟩, ⟨678, true, (315643/1000000)⟩, ⟨369, true, (13157/62500)⟩, ⟨367, true, (82491/250000)⟩, ⟨59, true, (148433/500000)⟩, ⟨146, true, (14099/50000)⟩, ⟨67, true, (7439/62500)⟩, ⟨56, true, (180637/1000000)⟩, ⟨139, true, (33669/200000)⟩, ⟨147, true, (137933/1000000)⟩, ⟨57, true, (153829/1000000)⟩, ⟨36, true, (20789/200000)⟩, ⟨358, true, (127249/1000000)⟩, ⟨38, true, (10951/100000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨35, false, (215101/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 30, 31, 34, 36, 41, 43, 45, 47, 51, 54, 58, 59, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,4, false⟩, [41, 7, 28, 32, 20, 2], ⟨346, true, (336517/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [42, 48, 32, 17, 35, 41], ⟨78, false, (603437/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [20, 26, 29, 34, 36, 0], ⟨68, false, (9/64)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 6, 54, 31, 24, 12, 53], ⟨236, true, (163199/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [2, 26, 55, 31, 20, 38], ⟨36, true, (1669/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [3, 27, 56, 32, 16, 15], ⟨69, true, (33869/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [4, 28, 57, 33, 47, 12, 39], ⟨356, false, (278139/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [46, 30, 56, 3, 61, 24, 59], ⟨16, true, (3033/25000)⟩⟩]
def state55 : List Endpoint := [⟨16, true, (3033/25000)⟩, ⟨356, false, (278139/500000)⟩, ⟨69, true, (33869/250000)⟩, ⟨36, true, (1669/15625)⟩, ⟨236, true, (163199/1000000)⟩, ⟨68, false, (9/64)⟩, ⟨78, false, (603437/1000000)⟩, ⟨346, true, (336517/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [1, 50, 32, 55, 27, 36], ⟨57, true, (160021/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [2, 51, 33, 56, 43, 49, 6], ⟨78, false, (586729/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [3, 52, 34, 57, 58, 48, 36], ⟨147, false, (5939/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [4, 53, 35, 58, 19, 12], ⟨157, true, (165409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,8, true⟩, [5, 54, 36, 59, 45, 15], ⟨578, true, (53599/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [6, 55, 37, 60, 18, 13], ⟨579, true, (19751/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [51, 0, 58, 59, 34, 33, 29], ⟨37, true, (569249/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [52, 1, 59, 60, 68, 43, 9], ⟨67, true, (15853/125000)⟩⟩]
def state56 : List Endpoint := [⟨67, true, (15853/125000)⟩, ⟨37, true, (569249/1000000)⟩, ⟨579, true, (19751/125000)⟩, ⟨578, true, (53599/500000)⟩, ⟨157, true, (165409/1000000)⟩, ⟨147, false, (5939/40000)⟩, ⟨78, false, (586729/1000000)⟩, ⟨57, true, (160021/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨67, true, (15853/125000)⟩, ⟨37, true, (569249/1000000)⟩, ⟨579, true, (19751/125000)⟩, ⟨578, true, (53599/500000)⟩, ⟨157, true, (165409/1000000)⟩, ⟨147, false, (5939/40000)⟩, ⟨78, false, (586729/1000000)⟩, ⟨57, true, (160021/1000000)⟩, ⟨16, true, (3033/25000)⟩, ⟨356, false, (278139/500000)⟩, ⟨36, true, (1669/15625)⟩, ⟨346, true, (336517/1000000)⟩, ⟨156, false, (434239/1000000)⟩, ⟨356, true, (128991/250000)⟩, ⟨135, true, (689073/1000000)⟩, ⟨89, true, (58611/125000)⟩, ⟨58, true, (48343/62500)⟩, ⟨48, true, (246461/500000)⟩, ⟨39, false, (351941/500000)⟩, ⟨369, true, (13157/62500)⟩, ⟨59, true, (148433/500000)⟩, ⟨139, true, (33669/200000)⟩, ⟨147, true, (137933/1000000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 20, 23, 24, 26, 28, 29, 30, 39, 41, 45, 46, 51, 52, 53, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [25, 2, 29, 30, 17, 16, 15], ⟨78, true, (558689/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [26, 3, 30, 31, 34, 15, 22], ⟨137, true, (95727/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [27, 4, 31, 32, 13, 15, 21], ⟨367, true, (345573/1000000)⟩⟩, ⟨.polynomial 0, [4, 10, 35], ⟨35, true, (82227/100000)⟩⟩, ⟨.polynomial 66, [14, 12, 35], ⟨13, true, (20071/62500)⟩⟩, ⟨.polynomial 108, [12, 4, 8], ⟨58, true, (206477/250000)⟩⟩, ⟨.polynomial 1, [38, 4, 10], ⟨135, true, (184261/250000)⟩⟩, ⟨.polynomial 136, [39, 4, 34], ⟨356, true, (531573/1000000)⟩⟩]
def state57 : List Endpoint := [⟨356, true, (531573/1000000)⟩, ⟨135, true, (184261/250000)⟩, ⟨58, true, (206477/250000)⟩, ⟨13, true, (20071/62500)⟩, ⟨35, true, (82227/100000)⟩, ⟨367, true, (345573/1000000)⟩, ⟨137, true, (95727/200000)⟩, ⟨78, true, (558689/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 2, [38, 30, 12], ⟨145, true, (198171/500000)⟩⟩, ⟨.polynomial 3, [39, 38, 11], ⟨459, true, (43001/125000)⟩⟩, ⟨.polynomial 5, [6, 45, 5, 30, 28], ⟨15, true, (122041/500000)⟩⟩, ⟨.polynomial 154, [18, 45, 5, 11, 17], ⟨56, true, (203887/1000000)⟩⟩, ⟨.polynomial 76, [37, 17, 3, 41, 42], ⟨149, false, (174791/1000000)⟩⟩, ⟨.polynomial 155, [2, 5, 1, 6, 39], ⟨156, true, (325453/1000000)⟩⟩, ⟨.polynomial 155, [40, 26, 2, 7, 6], ⟨15, false, (420163/1000000)⟩⟩, ⟨.polynomial 78, [8, 42, 47, 1, 24], ⟨157, true, (177631/1000000)⟩⟩]
def state58 : List Endpoint := [⟨157, true, (177631/1000000)⟩, ⟨15, false, (420163/1000000)⟩, ⟨156, true, (325453/1000000)⟩, ⟨149, false, (174791/1000000)⟩, ⟨56, true, (203887/1000000)⟩, ⟨15, true, (122041/500000)⟩, ⟨459, true, (43001/125000)⟩, ⟨145, true, (198171/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨157, true, (177631/1000000)⟩, ⟨15, false, (420163/1000000)⟩, ⟨156, true, (325453/1000000)⟩, ⟨149, false, (174791/1000000)⟩, ⟨459, true, (43001/125000)⟩, ⟨135, true, (184261/250000)⟩, ⟨13, true, (20071/62500)⟩, ⟨356, false, (278139/500000)⟩, ⟨157, false, (36991/200000)⟩, ⟨579, false, (8587/50000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨19, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 6, 9, 11, 25, 39, 40, 43, 44, 46, 48, 49, 51] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 78, [7, 8, 13, 2, 10], ⟨135, false, (780853/1000000)⟩⟩, ⟨.polynomial 17, [13, 12, 5, 1, 10], ⟨145, true, (406169/1000000)⟩⟩, ⟨.polynomial 19, [8, 13, 17, 7, 3], ⟨139, true, (11711/50000)⟩⟩, ⟨.polynomial 156, [17, 14, 0, 1, 6], ⟨135, true, (211137/250000)⟩⟩]
def state59 : List Endpoint := [⟨135, true, (211137/250000)⟩, ⟨139, true, (11711/50000)⟩, ⟨145, true, (406169/1000000)⟩, ⟨135, false, (780853/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS hEQS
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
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
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 0) (u := 3) (low := (211137/250000)) (high := (780853/1000000))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmpmppp.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpppp
