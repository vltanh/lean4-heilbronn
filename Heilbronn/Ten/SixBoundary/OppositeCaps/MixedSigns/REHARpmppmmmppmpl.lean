module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmppmmmppmp

/-! The scalar contradiction of the HA/RE route Rpmppmmmppmpl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppmpl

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

open MixedSigns.RE_HA (base)

def splitBox : Box := [((128311/1000000),(402977/1000000)), ((74781/500000),(461357/1000000)), ((156017/250000),(874361/1000000)), ((4119/8000),(868501/1000000)), ((143073/250000),(874361/1000000)), ((123977/200000),(868501/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(3827/6250)), ((434647/1000000),(390691/500000)), ((303399/1000000),(61073/125000)), ((821701/1000000),1), ((25661/200000),(234581/500000)), ((167167/1000000),(234593/500000)), ((422277/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-88085624461/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-6386834823/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-142277823443/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-133159072681/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((1217477641/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-116777590733/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-15001908159/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((92499634379/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((3816890517/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-685042249/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((33928332151/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-115658175893/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1344209289/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-101201245639/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((27355477203/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-223460747/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨138, false, (154821577237/250000000000)⟩, ⟨359, false, (353597/500000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨89, false, (217922953779/250000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨17, false, (28918557129/50000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨35, false, (874361/1000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (15001908159/100000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8232119721/20000000000)⟩, ⟨249, true, (110161762757/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (209120450889/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (47496742459/250000000000)⟩, ⟨39, true, (68587706279/200000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (15268936347/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((15268936347/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (40496669019/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((40496669019/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (185049/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((185049/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (154821577237/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((154821577237/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (353597/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((353597/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874361/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874361/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (772750975401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((772750975401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (868501/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((868501/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (33927167619/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((33927167619/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (468156494329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((468156494329/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (404387530241/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((404387530241/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (15923992547/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((15923992547/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (205012846751/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((205012846751/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (1346197801/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((1346197801/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868501/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868501/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (629488656299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((629488656299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (217922953779/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((217922953779/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (90069422073/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((90069422073/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (28918557129/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((28918557129/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (308226615333/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((308226615333/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (435847123083/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((435847123083/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (64719326859/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((64719326859/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (201767063953/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((201767063953/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (32894903623/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((32894903623/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (64719326859/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((64719326859/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874361/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874361/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (202503257541/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((202503257541/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (464511906933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((464511906933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (354374362913/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((354374362913/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (154437439017/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((154437439017/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (240358356297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-240358356297/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (131499/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-131499/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (9048445191/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-9048445191/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (52806835139/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-52806835139/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (15001908159/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-15001908159/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8232119721/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8232119721/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (110161762757/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-110161762757/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (209120450889/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-209120450889/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (47496742459/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-47496742459/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (68587706279/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-68587706279/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (9425054107/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9425054107/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1366561/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (38/125) (561/1000) (38/125) (1366561/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (561/1000) (314723398131/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (314723398131/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-314723398131/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 61, 56], ⟨147, false, (496501/1000000)⟩⟩, ⟨.polynomial 1, [58, 55, 35], ⟨128, true, (336019/1000000)⟩⟩, ⟨.polynomial 2, [88, 76, 85, 84, 25], ⟨25, true, (47239/200000)⟩⟩, ⟨.polynomial 3, [89, 69, 86, 84, 26], ⟨28, true, (55017/500000)⟩⟩, ⟨.polynomial 4, [86, 72, 84, 80, 23], ⟨36, true, (142737/1000000)⟩⟩, ⟨.polynomial 5, [81, 71, 80, 73, 24], ⟨68, true, (41949/250000)⟩⟩, ⟨.polynomial 6, [71, 55, 70, 58, 9], ⟨234, true, (121199/1000000)⟩⟩, ⟨.polynomial 7, [85, 68, 84, 69, 36], ⟨147, true, (146481/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (146481/1000000)⟩, ⟨234, true, (121199/1000000)⟩, ⟨68, true, (41949/250000)⟩, ⟨36, true, (142737/1000000)⟩, ⟨28, true, (55017/500000)⟩, ⟨25, true, (47239/200000)⟩, ⟨128, true, (336019/1000000)⟩, ⟨147, false, (496501/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 54, 65, 60, 23], ⟨146, true, (180547/1000000)⟩⟩, ⟨.polynomial 9, [68, 55, 66, 57, 24], ⟨156, true, (29273/200000)⟩⟩, ⟨.polynomial 10, [75, 46, 65, 58, 22], ⟨139, true, (228663/1000000)⟩⟩, ⟨.polynomial 11, [73, 47, 66, 53, 23], ⟨149, true, (123443/1000000)⟩⟩, ⟨.polynomial 12, [89, 68, 84, 73, 11], ⟨27, true, (104519/1000000)⟩⟩, ⟨.polynomial 13, [85, 43, 80, 45, 30], ⟨179, true, (72019/500000)⟩⟩, ⟨.polynomial 14, [83, 44, 81, 45, 31], ⟨679, true, (3841/40000)⟩⟩, ⟨.polynomial 15, [11, 58, 81, 79, 23], ⟨38, true, (112289/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (112289/1000000)⟩, ⟨679, true, (3841/40000)⟩, ⟨179, true, (72019/500000)⟩, ⟨27, true, (104519/1000000)⟩, ⟨149, true, (123443/1000000)⟩, ⟨139, true, (228663/1000000)⟩, ⟨156, true, (29273/200000)⟩, ⟨146, true, (180547/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 46, 82, 48, 16], ⟨78, true, (74079/500000)⟩⟩, ⟨.polynomial 17, [82, 93, 63, 14, 74, 99, 38], ⟨236, true, (16071/100000)⟩⟩, ⟨.polynomial 18, [81, 91, 60, 102, 80, 94, 30], ⟨46, true, (62629/500000)⟩⟩, ⟨.polynomial 19, [82, 91, 61, 6, 78, 96, 33], ⟨57, true, (149527/1000000)⟩⟩, ⟨.polynomial 20, [96, 9, 88, 68, 94, 66, 44], ⟨569, true, (31233/200000)⟩⟩, ⟨.polynomial 21, [9, 3, 76, 72, 81, 67, 35], ⟨369, true, (79827/500000)⟩⟩, ⟨.polynomial 22, [6, 55, 65, 95, 88, 68, 45], ⟨168, true, (30683/250000)⟩⟩, ⟨.polynomial 23, [108, 55, 84, 94, 100, 21, 25], ⟨27, true, (56163/500000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (56163/500000)⟩, ⟨168, true, (30683/250000)⟩, ⟨369, true, (79827/500000)⟩, ⟨569, true, (31233/200000)⟩, ⟨57, true, (149527/1000000)⟩, ⟨46, true, (62629/500000)⟩, ⟨236, true, (16071/100000)⟩, ⟨78, true, (74079/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [87, 57, 66, 77, 86, 3, 36], ⟨469, true, (89357/500000)⟩⟩, ⟨.polynomial 25, [18, 57, 87, 70, 90, 63, 32], ⟨278, true, (117167/1000000)⟩⟩, ⟨.polynomial 26, [2, 103, 87], ⟨24, true, (149163/500000)⟩⟩, ⟨.polynomial 27, [22, 100, 73], ⟨13, true, (328737/1000000)⟩⟩, ⟨.polynomial 28, [23, 96, 6], ⟨39, true, (395391/1000000)⟩⟩, ⟨.polynomial 29, [10, 102, 20], ⟨14, true, (79761/200000)⟩⟩, ⟨.polynomial 30, [11, 98, 5], ⟨49, true, (99243/250000)⟩⟩, ⟨.polynomial 31, [108, 14, 69], ⟨48, true, (167079/500000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (167079/500000)⟩, ⟨49, true, (99243/250000)⟩, ⟨14, true, (79761/200000)⟩, ⟨39, true, (395391/1000000)⟩, ⟨13, true, (328737/1000000)⟩, ⟨24, true, (149163/500000)⟩, ⟨278, true, (117167/1000000)⟩, ⟨469, true, (89357/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [108, 100, 11], ⟨59, true, (68433/200000)⟩⟩, ⟨.polynomial 33, [106, 27, 10], ⟨18, true, (47941/125000)⟩⟩, ⟨.polynomial 34, [103, 102, 19], ⟨79, true, (11281/40000)⟩⟩, ⟨.polynomial 35, [17, 92, 81], ⟨123, true, (34671/100000)⟩⟩, ⟨.polynomial 36, [28, 74, 68], ⟨148, true, (332481/1000000)⟩⟩, ⟨.polynomial 37, [69, 23, 67], ⟨189, true, (165019/500000)⟩⟩, ⟨.polynomial 38, [6, 67], ⟨248, true, (132373/1000000)⟩⟩, ⟨.polynomial 39, [6, 66], ⟨259, true, (93399/500000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (93399/500000)⟩, ⟨248, true, (132373/1000000)⟩, ⟨189, true, (165019/500000)⟩, ⟨148, true, (332481/1000000)⟩, ⟨123, true, (34671/100000)⟩, ⟨79, true, (11281/40000)⟩, ⟨18, true, (47941/125000)⟩, ⟨59, true, (68433/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨259, true, (93399/500000)⟩, ⟨248, true, (132373/1000000)⟩, ⟨189, true, (165019/500000)⟩, ⟨148, true, (332481/1000000)⟩, ⟨123, true, (34671/100000)⟩, ⟨79, true, (11281/40000)⟩, ⟨18, true, (47941/125000)⟩, ⟨59, true, (68433/200000)⟩, ⟨48, true, (167079/500000)⟩, ⟨49, true, (99243/250000)⟩, ⟨14, true, (79761/200000)⟩, ⟨39, true, (395391/1000000)⟩, ⟨13, true, (328737/1000000)⟩, ⟨24, true, (149163/500000)⟩, ⟨278, true, (117167/1000000)⟩, ⟨27, true, (56163/500000)⟩, ⟨369, true, (79827/500000)⟩, ⟨569, true, (31233/200000)⟩, ⟨57, true, (149527/1000000)⟩, ⟨78, true, (74079/500000)⟩, ⟨38, true, (112289/1000000)⟩, ⟨179, true, (72019/500000)⟩, ⟨156, true, (29273/200000)⟩, ⟨146, true, (180547/1000000)⟩, ⟨68, true, (41949/250000)⟩, ⟨36, true, (142737/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨359, false, (353597/500000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨89, false, (217922953779/250000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨17, false, (28918557129/50000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨35, false, (874361/1000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8232119721/20000000000)⟩, ⟨249, true, (110161762757/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47496742459/250000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 23, 24, 26, 30, 31, 34, 35, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 113, 116, 117, 119, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5, 52], ⟨279, true, (76983/500000)⟩⟩, ⟨.polynomial 41, [13, 44], ⟨37, true, (142879/1000000)⟩⟩, ⟨.polynomial 42, [6, 36], ⟨239, true, (47011/250000)⟩⟩, ⟨.polynomial 43, [6, 29], ⟨489, true, (133981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [58, 83, 92, 19, 24, 86, 74], ⟨378, true, (95903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [59, 84, 93, 20, 15, 85], ⟨147, true, (164517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [60, 85, 94, 21, 15, 84], ⟨479, true, (1261/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [61, 86, 95, 22, 14, 7, 68], ⟨579, true, (144631/1000000)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (144631/1000000)⟩, ⟨479, true, (1261/10000)⟩, ⟨147, true, (164517/1000000)⟩, ⟨378, true, (95903/1000000)⟩, ⟨489, true, (133981/1000000)⟩, ⟨239, true, (47011/250000)⟩, ⟨37, true, (142879/1000000)⟩, ⟨279, true, (76983/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 76, 26, 6, 16, 78, 70], ⟨478, true, (2373/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 76, 95, 34, 28, 4, 65], ⟨678, true, (101343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [59, 77, 96, 35, 93, 75, 12], ⟨689, true, (34989/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 33, 97, 98, 24, 92, 91], ⟨246, true, (68601/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [58, 34, 98, 99, 100, 75, 6], ⟨467, true, (25819/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [57, 30, 97, 100, 103, 24], ⟨36, true, (3013/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [58, 31, 98, 101, 64, 43], ⟨356, false, (717233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 8, 14, 94, 97, 85, 80], ⟨378, true, (113559/1000000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (113559/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨36, true, (3013/20000)⟩, ⟨467, true, (25819/250000)⟩, ⟨246, true, (68601/200000)⟩, ⟨689, true, (34989/100000)⟩, ⟨678, true, (101343/1000000)⟩, ⟨478, true, (2373/20000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [52, 74, 30, 92, 108, 103, 40], ⟨67, true, (12717/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [53, 75, 31, 93, 108, 24, 100], ⟨79, true, (336769/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 73, 17, 32, 99, 80, 79], ⟨457, true, (56697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [50, 12, 85, 90, 112, 32, 110], ⟨27, true, (28019/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [51, 13, 86, 91, 24, 100, 94], ⟨127, true, (169997/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 14, 87, 92, 88, 44, 78], ⟨167, true, (6471/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [48, 77, 43, 78, 26, 104, 19], ⟨237, true, (18263/125000)⟩⟩, ⟨.polynomial 44, [30, 75], ⟨259, true, (256233/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (256233/1000000)⟩, ⟨237, true, (18263/125000)⟩, ⟨167, true, (6471/62500)⟩, ⟨127, true, (169997/500000)⟩, ⟨27, true, (28019/200000)⟩, ⟨457, true, (56697/500000)⟩, ⟨79, true, (336769/1000000)⟩, ⟨67, true, (12717/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨259, true, (256233/1000000)⟩, ⟨237, true, (18263/125000)⟩, ⟨167, true, (6471/62500)⟩, ⟨127, true, (169997/500000)⟩, ⟨27, true, (28019/200000)⟩, ⟨457, true, (56697/500000)⟩, ⟨79, true, (336769/1000000)⟩, ⟨67, true, (12717/125000)⟩, ⟨378, true, (113559/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨36, true, (3013/20000)⟩, ⟨467, true, (25819/250000)⟩, ⟨246, true, (68601/200000)⟩, ⟨689, true, (34989/100000)⟩, ⟨678, true, (101343/1000000)⟩, ⟨478, true, (2373/20000)⟩, ⟨579, true, (144631/1000000)⟩, ⟨489, true, (133981/1000000)⟩, ⟨248, true, (132373/1000000)⟩, ⟨189, true, (165019/500000)⟩, ⟨123, true, (34671/100000)⟩, ⟨18, true, (47941/125000)⟩, ⟨59, true, (68433/200000)⟩, ⟨369, true, (79827/500000)⟩, ⟨38, true, (112289/1000000)⟩, ⟨156, true, (29273/200000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨89, false, (217922953779/250000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8232119721/20000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47496742459/250000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 25, 26, 28, 30, 31, 40, 44, 46, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [75, 49], ⟨289, true, (88839/200000)⟩⟩, ⟨.polynomial 46, [21, 34], ⟨239, true, (113967/500000)⟩⟩, ⟨.polynomial 47, [9, 16], ⟨89, true, (709929/1000000)⟩⟩, ⟨.polynomial 48, [14, 5], ⟨124, true, (356831/500000)⟩⟩, ⟨.polynomial 49, [8, 84, 77], ⟨24, true, (65219/200000)⟩⟩, ⟨.polynomial 50, [15, 81, 28], ⟨39, true, (50413/125000)⟩⟩, ⟨.polynomial 51, [84, 13, 8], ⟨17, true, (9321/31250)⟩⟩, ⟨.polynomial 52, [8, 78, 70], ⟨235, true, (41513/125000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (41513/125000)⟩, ⟨17, true, (9321/31250)⟩, ⟨39, true, (50413/125000)⟩, ⟨24, true, (65219/200000)⟩, ⟨124, true, (356831/500000)⟩, ⟨89, true, (709929/1000000)⟩, ⟨239, true, (113967/500000)⟩, ⟨289, true, (88839/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 53, [81, 79, 13], ⟨245, true, (149697/500000)⟩⟩, ⟨.polynomial 54, [72, 70, 25], ⟨359, true, (330631/1000000)⟩⟩, ⟨.polynomial 55, [18, 71, 62], ⟨389, true, (299559/1000000)⟩⟩, ⟨.polynomial 2, [96, 33, 94, 93, 57], ⟨25, true, (121669/500000)⟩⟩, ⟨.polynomial 3, [97, 9, 95, 36, 58], ⟨28, true, (118379/1000000)⟩⟩, ⟨.polynomial 4, [95, 89, 7, 92, 55], ⟨36, true, (37961/250000)⟩⟩, ⟨.polynomial 56, [34, 32, 88, 10, 48], ⟨234, true, (138809/1000000)⟩⟩, ⟨.polynomial 8, [11, 77, 85, 82, 54], ⟨146, true, (183451/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (183451/1000000)⟩, ⟨234, true, (138809/1000000)⟩, ⟨36, true, (37961/250000)⟩, ⟨28, true, (118379/1000000)⟩, ⟨25, true, (121669/500000)⟩, ⟨389, true, (299559/1000000)⟩, ⟨359, true, (330631/1000000)⟩, ⟨245, true, (149697/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [36, 72, 85, 80, 52], ⟨139, true, (118171/500000)⟩⟩, ⟨.polynomial 12, [97, 20, 10, 90, 67], ⟨147, true, (83751/500000)⟩⟩, ⟨.polynomial 13, [11, 70, 24, 71, 59], ⟨179, true, (6557/40000)⟩⟩, ⟨.polynomial 15, [6, 8, 16, 93, 51], ⟨38, true, (2393/20000)⟩⟩, ⟨.polynomial 57, [0, 39, 41, 9, 60], ⟨138, true, (177101/1000000)⟩⟩, ⟨.polynomial 16, [42, 73, 18, 74, 47], ⟨78, true, (333/2000)⟩⟩, ⟨.polynomial 58, [44, 39, 19, 80, 67], ⟨589, true, (138609/1000000)⟩⟩, ⟨.polynomial 17, [43, 102, 85, 11, 93, 105, 67], ⟨236, true, (171467/1000000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (171467/1000000)⟩, ⟨589, true, (138609/1000000)⟩, ⟨78, true, (333/2000)⟩, ⟨138, true, (177101/1000000)⟩, ⟨38, true, (2393/20000)⟩, ⟨179, true, (6557/40000)⟩, ⟨147, true, (83751/500000)⟩, ⟨139, true, (118171/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 18, [15, 102, 84, 108, 20, 103, 60], ⟨46, true, (129801/1000000)⟩⟩, ⟨.polynomial 19, [16, 18, 85, 29, 97, 105, 63], ⟨57, true, (42027/250000)⟩⟩, ⟨.polynomial 59, [107, 94, 84, 110, 48, 38, 71], ⟨256, true, (178029/1000000)⟩⟩, ⟨.polynomial 20, [106, 10, 103, 91, 49, 89, 74], ⟨569, true, (33269/200000)⟩⟩, ⟨.polynomial 60, [5, 108, 25, 33, 50, 43, 71], ⟨479, true, (9607/62500)⟩⟩, ⟨.polynomial 22, [9, 83, 18, 107, 26, 91, 75], ⟨168, true, (127691/1000000)⟩⟩, ⟨.polynomial 61, [10, 11, 19, 23, 24, 83, 70], ⟨137, true, (16803/100000)⟩⟩, ⟨.polynomial 62, [51, 44, 10, 99, 105, 85, 65], ⟨369, true, (181051/1000000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (181051/1000000)⟩, ⟨137, true, (16803/100000)⟩, ⟨168, true, (127691/1000000)⟩, ⟨479, true, (9607/62500)⟩, ⟨569, true, (33269/200000)⟩, ⟨256, true, (178029/1000000)⟩, ⟨57, true, (42027/250000)⟩, ⟨46, true, (129801/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [17, 85, 28, 40, 52, 47, 63], ⟨278, true, (77771/500000)⟩⟩, ⟨.polynomial 27, [19, 111, 95], ⟨13, true, (84461/250000)⟩⟩, ⟨.polynomial 28, [20, 110, 2], ⟨39, true, (85179/200000)⟩⟩, ⟨.polynomial 29, [10, 113, 19], ⟨14, true, (101563/250000)⟩⟩, ⟨.polynomial 31, [116, 14, 51], ⟨48, true, (7563/20000)⟩⟩, ⟨.polynomial 32, [116, 113, 9], ⟨59, true, (70469/200000)⟩⟩, ⟨.polynomial 63, [12, 16, 93], ⟨58, true, (53451/125000)⟩⟩, ⟨.polynomial 35, [15, 109, 101], ⟨123, true, (357467/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (357467/1000000)⟩, ⟨58, true, (53451/125000)⟩, ⟨59, true, (70469/200000)⟩, ⟨48, true, (7563/20000)⟩, ⟨14, true, (101563/250000)⟩, ⟨39, true, (85179/200000)⟩, ⟨13, true, (84461/250000)⟩, ⟨278, true, (77771/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [13, 110, 65], ⟨125, true, (208697/500000)⟩⟩, ⟨.polynomial 65, [112, 8, 96], ⟨258, true, (170771/500000)⟩⟩, ⟨.polynomial 36, [24, 57, 95], ⟨148, true, (23697/62500)⟩⟩, ⟨.polynomial 37, [96, 24, 95], ⟨189, true, (13997/40000)⟩⟩, ⟨.polynomial 38, [7, 95], ⟨248, true, (149799/1000000)⟩⟩, ⟨.polynomial 66, [48, 78], ⟨279, true, (92201/500000)⟩⟩, ⟨.polynomial 43, [3, 72], ⟨489, true, (38197/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [98, 120, 127, 51, 11, 43], ⟨147, true, (168599/1000000)⟩⟩]
def state13 : List Endpoint := [⟨147, true, (168599/1000000)⟩, ⟨489, true, (38197/250000)⟩, ⟨279, true, (92201/500000)⟩, ⟨248, true, (149799/1000000)⟩, ⟨189, true, (13997/40000)⟩, ⟨148, true, (23697/62500)⟩, ⟨258, true, (170771/500000)⟩, ⟨125, true, (208697/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨147, true, (168599/1000000)⟩, ⟨489, true, (38197/250000)⟩, ⟨279, true, (92201/500000)⟩, ⟨248, true, (149799/1000000)⟩, ⟨189, true, (13997/40000)⟩, ⟨148, true, (23697/62500)⟩, ⟨258, true, (170771/500000)⟩, ⟨125, true, (208697/500000)⟩, ⟨123, true, (357467/1000000)⟩, ⟨58, true, (53451/125000)⟩, ⟨59, true, (70469/200000)⟩, ⟨14, true, (101563/250000)⟩, ⟨39, true, (85179/200000)⟩, ⟨13, true, (84461/250000)⟩, ⟨278, true, (77771/500000)⟩, ⟨369, true, (181051/1000000)⟩, ⟨137, true, (16803/100000)⟩, ⟨168, true, (127691/1000000)⟩, ⟨479, true, (9607/62500)⟩, ⟨569, true, (33269/200000)⟩, ⟨256, true, (178029/1000000)⟩, ⟨236, true, (171467/1000000)⟩, ⟨78, true, (333/2000)⟩, ⟨138, true, (177101/1000000)⟩, ⟨38, true, (2393/20000)⟩, ⟨179, true, (6557/40000)⟩, ⟨146, true, (183451/1000000)⟩, ⟨36, true, (37961/250000)⟩, ⟨28, true, (118379/1000000)⟩, ⟨389, true, (299559/1000000)⟩, ⟨359, true, (330631/1000000)⟩, ⟨245, true, (149697/500000)⟩, ⟨235, true, (41513/125000)⟩, ⟨24, true, (65219/200000)⟩, ⟨124, true, (356831/500000)⟩, ⟨89, true, (709929/1000000)⟩, ⟨239, true, (113967/500000)⟩, ⟨289, true, (88839/200000)⟩, ⟨259, true, (256233/1000000)⟩, ⟨27, true, (28019/200000)⟩, ⟨457, true, (56697/500000)⟩, ⟨378, true, (113559/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨156, true, (29273/200000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 26, 27, 28, 29, 32, 34, 35, 37, 38, 39, 40, 43, 44, 45, 46, 47, 48, 52, 53, 56, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 124, 125, 126, 127, 128, 130, 131, 132, 133] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [68, 89, 95, 39, 10, 38, 75], ⟨579, true, (156617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 86, 92, 99, 97, 33, 31], ⟨356, true, (385497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 81, 95, 29, 24, 43, 72], ⟨678, true, (26629/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 82, 96, 30, 38, 32, 7], ⟨689, true, (46293/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 47, 97, 98, 37, 35, 38], ⟨246, true, (364961/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [66, 48, 98, 99, 100, 45, 5], ⟨467, true, (106793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [65, 25, 97, 100, 102, 18], ⟨36, true, (38813/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [66, 26, 98, 101, 16, 42], ⟨68, true, (42903/250000)⟩⟩]
def state14 : List Endpoint := [⟨68, true, (42903/250000)⟩, ⟨36, true, (38813/250000)⟩, ⟨467, true, (106793/1000000)⟩, ⟨246, true, (364961/1000000)⟩, ⟨689, true, (46293/125000)⟩, ⟨678, true, (26629/250000)⟩, ⟨356, true, (385497/1000000)⟩, ⟨579, true, (156617/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [67, 27, 99, 102, 36, 14, 45], ⟨268, true, (201199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [66, 88, 96, 30, 16, 90], ⟨156, true, (147221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 28, 12, 99, 100, 92, 39], ⟨378, true, (115831/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [64, 83, 25, 99, 109, 105, 3], ⟨67, true, (51091/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [65, 84, 26, 100, 109, 22, 47], ⟨79, true, (171831/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [64, 84, 98, 100, 103, 36, 42], ⟨368, true, (7537/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [64, 83, 16, 28, 45, 90, 89], ⟨457, true, (11563/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [63, 33, 93, 98, 114, 48, 112], ⟨27, true, (143437/1000000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (143437/1000000)⟩, ⟨457, true, (11563/100000)⟩, ⟨368, true, (7537/50000)⟩, ⟨79, true, (171831/500000)⟩, ⟨67, true, (51091/500000)⟩, ⟨378, true, (115831/1000000)⟩, ⟨156, true, (147221/1000000)⟩, ⟨268, true, (201199/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [64, 34, 94, 99, 24, 50, 102], ⟨127, true, (346919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 35, 95, 100, 96, 43, 88], ⟨167, true, (20777/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 92, 34, 98, 100, 94, 23], ⟨478, true, (30859/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [64, 89, 91, 93, 115, 32, 43], ⟨37, true, (200227/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 90, 92, 94, 18, 99, 6], ⟨367, true, (3593/25000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [65, 90, 46, 91, 29, 111, 57], ⟨237, true, (19227/125000)⟩⟩, ⟨.polynomial 44, [32, 88], ⟨259, true, (16491/62500)⟩⟩, ⟨.polynomial 45, [58, 89], ⟨289, true, (454391/1000000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (454391/1000000)⟩, ⟨259, true, (16491/62500)⟩, ⟨237, true, (19227/125000)⟩, ⟨367, true, (3593/25000)⟩, ⟨37, true, (200227/1000000)⟩, ⟨478, true, (30859/250000)⟩, ⟨167, true, (20777/200000)⟩, ⟨127, true, (346919/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨289, true, (454391/1000000)⟩, ⟨259, true, (16491/62500)⟩, ⟨237, true, (19227/125000)⟩, ⟨367, true, (3593/25000)⟩, ⟨37, true, (200227/1000000)⟩, ⟨478, true, (30859/250000)⟩, ⟨167, true, (20777/200000)⟩, ⟨127, true, (346919/1000000)⟩, ⟨27, true, (143437/1000000)⟩, ⟨457, true, (11563/100000)⟩, ⟨79, true, (171831/500000)⟩, ⟨67, true, (51091/500000)⟩, ⟨378, true, (115831/1000000)⟩, ⟨156, true, (147221/1000000)⟩, ⟨268, true, (201199/1000000)⟩, ⟨68, true, (42903/250000)⟩, ⟨36, true, (38813/250000)⟩, ⟨467, true, (106793/1000000)⟩, ⟨246, true, (364961/1000000)⟩, ⟨689, true, (46293/125000)⟩, ⟨678, true, (26629/250000)⟩, ⟨356, true, (385497/1000000)⟩, ⟨579, true, (156617/1000000)⟩, ⟨489, true, (38197/250000)⟩, ⟨248, true, (149799/1000000)⟩, ⟨189, true, (13997/40000)⟩, ⟨123, true, (357467/1000000)⟩, ⟨59, true, (70469/200000)⟩, ⟨14, true, (101563/250000)⟩, ⟨369, true, (181051/1000000)⟩, ⟨168, true, (127691/1000000)⟩, ⟨256, true, (178029/1000000)⟩, ⟨38, true, (2393/20000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 32, 34, 35, 39, 41, 44, 48, 66, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [26, 40], ⟨239, true, (47001/200000)⟩⟩, ⟨.polynomial 47, [12, 21], ⟨89, true, (178887/250000)⟩⟩, ⟨.polynomial 48, [19, 8], ⟨124, true, (89691/125000)⟩⟩, ⟨.polynomial 49, [11, 85, 79], ⟨24, true, (329437/1000000)⟩⟩, ⟨.polynomial 50, [20, 82, 33], ⟨39, true, (429303/1000000)⟩⟩, ⟨.polynomial 51, [85, 16, 11], ⟨17, true, (299067/1000000)⟩⟩, ⟨.polynomial 67, [86, 21, 36], ⟨18, true, (392303/1000000)⟩⟩, ⟨.polynomial 52, [9, 82, 75], ⟨235, true, (42477/125000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (42477/125000)⟩, ⟨18, true, (392303/1000000)⟩, ⟨17, true, (299067/1000000)⟩, ⟨39, true, (429303/1000000)⟩, ⟨24, true, (329437/1000000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (178887/250000)⟩, ⟨239, true, (47001/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [84, 83, 17], ⟨245, true, (30163/100000)⟩⟩, ⟨.polynomial 68, [40, 83, 22], ⟨125, true, (1673/4000)⟩⟩, ⟨.polynomial 1, [84, 24, 40], ⟨128, true, (42189/100000)⟩⟩, ⟨.polynomial 54, [79, 77, 33], ⟨359, true, (342617/1000000)⟩⟩, ⟨.polynomial 55, [24, 78, 70], ⟨389, true, (301831/1000000)⟩⟩, ⟨.polynomial 69, [30, 18, 33], ⟨468, true, (67349/200000)⟩⟩, ⟨.polynomial 2, [100, 41, 98, 97, 66], ⟨25, true, (244489/1000000)⟩⟩, ⟨.polynomial 3, [101, 13, 99, 47, 67], ⟨28, true, (15189/125000)⟩⟩]
def state18 : List Endpoint := [⟨28, true, (15189/125000)⟩, ⟨25, true, (244489/1000000)⟩, ⟨468, true, (67349/200000)⟩, ⟨389, true, (301831/1000000)⟩, ⟨359, true, (342617/1000000)⟩, ⟨128, true, (42189/100000)⟩, ⟨125, true, (1673/4000)⟩, ⟨245, true, (30163/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 4, [99, 94, 11, 97, 64], ⟨36, true, (155767/1000000)⟩⟩, ⟨.polynomial 56, [43, 41, 94, 14, 58], ⟨234, true, (37179/250000)⟩⟩, ⟨.polynomial 70, [14, 83, 46, 9, 63], ⟨45, true, (19097/100000)⟩⟩, ⟨.polynomial 8, [16, 86, 93, 90, 65], ⟨146, true, (184023/1000000)⟩⟩, ⟨.polynomial 10, [46, 81, 93, 89, 63], ⟨139, true, (118781/500000)⟩⟩, ⟨.polynomial 12, [103, 28, 15, 97, 77], ⟨147, true, (21191/125000)⟩⟩, ⟨.polynomial 13, [16, 80, 32, 81, 69], ⟨179, true, (16591/100000)⟩⟩, ⟨.polynomial 15, [7, 10, 21, 100, 62], ⟨38, true, (60849/500000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (60849/500000)⟩, ⟨179, true, (16591/100000)⟩, ⟨147, true, (21191/125000)⟩, ⟨139, true, (118781/500000)⟩, ⟨146, true, (184023/1000000)⟩, ⟨45, true, (19097/100000)⟩, ⟨234, true, (37179/250000)⟩, ⟨36, true, (155767/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [17, 82, 22, 83, 58], ⟨78, true, (42173/250000)⟩⟩, ⟨.polynomial 71, [102, 50, 14, 12, 64], ⟨138, true, (377/2000)⟩⟩, ⟨.polynomial 58, [53, 49, 24, 89, 77], ⟨589, true, (149157/1000000)⟩⟩, ⟨.polynomial 17, [53, 108, 94, 12, 101, 110, 77], ⟨236, true, (86589/500000)⟩⟩, ⟨.polynomial 18, [19, 108, 93, 113, 25, 109, 71], ⟨46, true, (130493/1000000)⟩⟩, ⟨.polynomial 19, [20, 23, 94, 37, 19, 111, 74], ⟨57, true, (17037/100000)⟩⟩, ⟨.polynomial 72, [99, 108, 97, 57, 51, 109, 82], ⟨156, true, (148929/1000000)⟩⟩, ⟨.polynomial 59, [12, 103, 94, 116, 58, 49, 82], ⟨256, true, (96027/500000)⟩⟩]
def state20 : List Endpoint := [⟨256, true, (96027/500000)⟩, ⟨156, true, (148929/1000000)⟩, ⟨57, true, (17037/100000)⟩, ⟨46, true, (130493/1000000)⟩, ⟨236, true, (86589/500000)⟩, ⟨589, true, (149157/1000000)⟩, ⟨138, true, (377/2000)⟩, ⟨78, true, (42173/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 20, [113, 11, 110, 101, 59, 99, 85], ⟨569, true, (167983/1000000)⟩⟩, ⟨.polynomial 60, [6, 115, 31, 42, 60, 38, 82], ⟨479, true, (40181/250000)⟩⟩, ⟨.polynomial 73, [60, 39, 8, 110, 111, 12, 75], ⟨347, true, (47863/500000)⟩⟩, ⟨.polynomial 22, [11, 95, 22, 115, 33, 102, 87], ⟨168, true, (25763/200000)⟩⟩, ⟨.polynomial 23, [32, 95, 112, 29, 118, 25, 72], ⟨27, true, (17961/125000)⟩⟩, ⟨.polynomial 62, [63, 56, 11, 109, 114, 97, 78], ⟨369, true, (24507/125000)⟩⟩, ⟨.polynomial 74, [19, 96, 101, 13, 65, 43, 89], ⟨578, true, (95333/1000000)⟩⟩, ⟨.polynomial 25, [21, 98, 36, 51, 65, 44, 77], ⟨278, true, (6497/40000)⟩⟩]
def state21 : List Endpoint := [⟨278, true, (6497/40000)⟩, ⟨578, true, (95333/1000000)⟩, ⟨369, true, (24507/125000)⟩, ⟨27, true, (17961/125000)⟩, ⟨168, true, (25763/200000)⟩, ⟨347, true, (47863/500000)⟩, ⟨479, true, (40181/250000)⟩, ⟨569, true, (167983/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨278, true, (6497/40000)⟩, ⟨578, true, (95333/1000000)⟩, ⟨369, true, (24507/125000)⟩, ⟨27, true, (17961/125000)⟩, ⟨168, true, (25763/200000)⟩, ⟨347, true, (47863/500000)⟩, ⟨479, true, (40181/250000)⟩, ⟨569, true, (167983/1000000)⟩, ⟨256, true, (96027/500000)⟩, ⟨156, true, (148929/1000000)⟩, ⟨57, true, (17037/100000)⟩, ⟨46, true, (130493/1000000)⟩, ⟨236, true, (86589/500000)⟩, ⟨138, true, (377/2000)⟩, ⟨78, true, (42173/250000)⟩, ⟨38, true, (60849/500000)⟩, ⟨179, true, (16591/100000)⟩, ⟨147, true, (21191/125000)⟩, ⟨146, true, (184023/1000000)⟩, ⟨45, true, (19097/100000)⟩, ⟨36, true, (155767/1000000)⟩, ⟨28, true, (15189/125000)⟩, ⟨468, true, (67349/200000)⟩, ⟨389, true, (301831/1000000)⟩, ⟨359, true, (342617/1000000)⟩, ⟨245, true, (30163/100000)⟩, ⟨235, true, (42477/125000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (178887/250000)⟩, ⟨239, true, (47001/200000)⟩, ⟨289, true, (454391/1000000)⟩, ⟨259, true, (16491/62500)⟩, ⟨367, true, (3593/25000)⟩, ⟨37, true, (200227/1000000)⟩, ⟨478, true, (30859/250000)⟩, ⟨127, true, (346919/1000000)⟩, ⟨457, true, (11563/100000)⟩, ⟨378, true, (115831/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 31, 32, 37, 38, 39, 40, 41, 43, 44, 45, 47, 49, 52, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 26, [3, 87, 81], ⟨24, true, (41211/125000)⟩⟩, ⟨.polynomial 27, [21, 86, 73], ⟨13, true, (341767/1000000)⟩⟩, ⟨.polynomial 28, [22, 85, 4], ⟨39, true, (444823/1000000)⟩⟩, ⟨.polynomial 29, [14, 88, 21], ⟨14, true, (101879/250000)⟩⟩, ⟨.polynomial 31, [91, 18, 38], ⟨48, true, (48141/125000)⟩⟩, ⟨.polynomial 32, [91, 88, 12], ⟨59, true, (353983/1000000)⟩⟩, ⟨.polynomial 63, [16, 20, 7], ⟨58, true, (86879/200000)⟩⟩, ⟨.polynomial 35, [19, 86, 79], ⟨123, true, (179589/500000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (179589/500000)⟩, ⟨58, true, (86879/200000)⟩, ⟨59, true, (353983/1000000)⟩, ⟨48, true, (48141/125000)⟩, ⟨14, true, (101879/250000)⟩, ⟨39, true, (444823/1000000)⟩, ⟨13, true, (341767/1000000)⟩, ⟨24, true, (41211/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [16, 87, 17], ⟨125, true, (433983/1000000)⟩⟩, ⟨.polynomial 65, [89, 9, 10], ⟨258, true, (175379/500000)⟩⟩, ⟨.polynomial 36, [27, 44, 74], ⟨148, true, (96491/250000)⟩⟩, ⟨.polynomial 37, [75, 27, 74], ⟨189, true, (35191/100000)⟩⟩, ⟨.polynomial 38, [7, 74], ⟨248, true, (38141/250000)⟩⟩, ⟨.polynomial 66, [48, 58], ⟨279, true, (94079/500000)⟩⟩, ⟨.polynomial 43, [3, 53], ⟨489, true, (155533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [77, 96, 102, 18, 9, 46, 83], ⟨579, true, (158011/1000000)⟩⟩]
def state23 : List Endpoint := [⟨579, true, (158011/1000000)⟩, ⟨489, true, (155533/1000000)⟩, ⟨279, true, (94079/500000)⟩, ⟨248, true, (38141/250000)⟩, ⟨189, true, (35191/100000)⟩, ⟨148, true, (96491/250000)⟩, ⟨258, true, (175379/500000)⟩, ⟨125, true, (433983/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 93, 99, 106, 104, 42, 40], ⟨356, true, (393109/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [77, 94, 100, 107, 36, 42, 85], ⟨456, true, (9649/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [77, 23, 105, 51, 104, 1, 0], ⟨567, true, (142629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 91, 104, 39, 33, 56, 83], ⟨678, true, (107157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 92, 105, 40, 48, 43, 8], ⟨689, true, (186667/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 30, 106, 107, 20, 46, 48], ⟨246, true, (7357/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [77, 31, 107, 108, 109, 58, 39], ⟨467, true, (6703/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [76, 30, 106, 109, 111, 20], ⟨36, true, (39527/250000)⟩⟩]
def state24 : List Endpoint := [⟨36, true, (39527/250000)⟩, ⟨467, true, (6703/62500)⟩, ⟨246, true, (7357/20000)⟩, ⟨689, true, (186667/500000)⟩, ⟨678, true, (107157/1000000)⟩, ⟨567, true, (142629/1000000)⟩, ⟨456, true, (9649/62500)⟩, ⟨356, true, (393109/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [77, 31, 107, 110, 17, 52], ⟨68, true, (173483/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [78, 32, 108, 111, 46, 15, 55], ⟨268, true, (41263/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [77, 98, 105, 38, 17, 100], ⟨156, true, (149671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 33, 13, 108, 109, 102, 50], ⟨378, true, (58041/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [75, 29, 28, 108, 118, 114, 3], ⟨67, true, (64/625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [76, 30, 29, 109, 118, 23, 57], ⟨79, true, (345287/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [75, 95, 107, 109, 112, 43, 53], ⟨368, true, (30691/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [75, 94, 17, 31, 56, 100, 99], ⟨457, true, (927/8000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (927/8000)⟩, ⟨368, true, (30691/200000)⟩, ⟨79, true, (345287/1000000)⟩, ⟨67, true, (64/625)⟩, ⟨378, true, (58041/500000)⟩, ⟨156, true, (149671/1000000)⟩, ⟨268, true, (41263/200000)⟩, ⟨68, true, (173483/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [74, 38, 103, 37, 123, 31, 121], ⟨27, true, (72263/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [75, 39, 104, 38, 25, 60, 111], ⟨127, true, (87113/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [76, 40, 105, 39, 106, 52, 99], ⟨167, true, (51977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [73, 16, 67, 108, 110, 104, 57], ⟨478, true, (24921/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [76, 100, 37, 103, 19, 108, 5], ⟨367, true, (727/5000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [76, 100, 53, 101, 35, 52, 34], ⟨37, true, (20441/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [77, 101, 54, 102, 30, 120, 67], ⟨237, true, (77577/500000)⟩⟩, ⟨.polynomial 44, [33, 99], ⟨259, true, (265083/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (265083/1000000)⟩, ⟨237, true, (77577/500000)⟩, ⟨37, true, (20441/100000)⟩, ⟨367, true, (727/5000)⟩, ⟨478, true, (24921/200000)⟩, ⟨167, true, (51977/500000)⟩, ⟨127, true, (87113/250000)⟩, ⟨27, true, (72263/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨259, true, (265083/1000000)⟩, ⟨237, true, (77577/500000)⟩, ⟨37, true, (20441/100000)⟩, ⟨367, true, (727/5000)⟩, ⟨478, true, (24921/200000)⟩, ⟨167, true, (51977/500000)⟩, ⟨127, true, (87113/250000)⟩, ⟨27, true, (72263/500000)⟩, ⟨457, true, (927/8000)⟩, ⟨79, true, (345287/1000000)⟩, ⟨67, true, (64/625)⟩, ⟨378, true, (58041/500000)⟩, ⟨156, true, (149671/1000000)⟩, ⟨268, true, (41263/200000)⟩, ⟨68, true, (173483/1000000)⟩, ⟨36, true, (39527/250000)⟩, ⟨467, true, (6703/62500)⟩, ⟨246, true, (7357/20000)⟩, ⟨689, true, (186667/500000)⟩, ⟨678, true, (107157/1000000)⟩, ⟨356, true, (393109/1000000)⟩, ⟨579, true, (158011/1000000)⟩, ⟨489, true, (155533/1000000)⟩, ⟨248, true, (38141/250000)⟩, ⟨189, true, (35191/100000)⟩, ⟨123, true, (179589/500000)⟩, ⟨59, true, (353983/1000000)⟩, ⟨14, true, (101879/250000)⟩, ⟨369, true, (24507/125000)⟩, ⟨168, true, (25763/200000)⟩, ⟨256, true, (96027/500000)⟩, ⟨38, true, (60849/500000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (178887/250000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 32, 34, 36, 42, 44, 48, 55, 67, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 45, [33, 56], ⟨289, true, (457987/1000000)⟩⟩, ⟨.polynomial 75, [33, 42], ⟨249, true, (114307/250000)⟩⟩, ⟨.polynomial 47, [12, 21], ⟨89, true, (716407/1000000)⟩⟩, ⟨.polynomial 48, [19, 8], ⟨124, true, (179513/250000)⟩⟩, ⟨.polynomial 49, [11, 87, 81], ⟨24, true, (165263/500000)⟩⟩, ⟨.polynomial 50, [20, 84, 33], ⟨39, true, (111791/250000)⟩⟩, ⟨.polynomial 51, [87, 16, 11], ⟨17, true, (149677/500000)⟩⟩, ⟨.polynomial 67, [88, 21, 36], ⟨18, true, (197649/500000)⟩⟩]
def state27 : List Endpoint := [⟨18, true, (197649/500000)⟩, ⟨17, true, (149677/500000)⟩, ⟨39, true, (111791/250000)⟩, ⟨24, true, (165263/500000)⟩, ⟨124, true, (179513/250000)⟩, ⟨89, true, (716407/1000000)⟩, ⟨249, true, (114307/250000)⟩, ⟨289, true, (457987/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [9, 84, 77], ⟨235, true, (170577/500000)⟩⟩, ⟨.polynomial 53, [86, 85, 17], ⟨245, true, (483/1600)⟩⟩, ⟨.polynomial 68, [40, 85, 22], ⟨125, true, (17389/40000)⟩⟩, ⟨.polynomial 1, [86, 24, 40], ⟨128, true, (42813/100000)⟩⟩, ⟨.polynomial 54, [81, 79, 33], ⟨359, true, (344011/1000000)⟩⟩, ⟨.polynomial 55, [24, 80, 72], ⟨389, true, (151041/500000)⟩⟩, ⟨.polynomial 69, [30, 18, 33], ⟨468, true, (33901/100000)⟩⟩, ⟨.polynomial 2, [102, 41, 100, 99, 68], ⟨25, true, (9787/40000)⟩⟩]
def state28 : List Endpoint := [⟨25, true, (9787/40000)⟩, ⟨468, true, (33901/100000)⟩, ⟨389, true, (151041/500000)⟩, ⟨359, true, (344011/1000000)⟩, ⟨128, true, (42813/100000)⟩, ⟨125, true, (17389/40000)⟩, ⟨245, true, (483/1600)⟩, ⟨235, true, (170577/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [103, 13, 101, 47, 69], ⟨28, true, (1911/15625)⟩⟩, ⟨.polynomial 4, [101, 96, 11, 99, 66], ⟨36, true, (158461/1000000)⟩⟩, ⟨.polynomial 56, [43, 41, 96, 14, 60], ⟨234, true, (150321/1000000)⟩⟩, ⟨.polynomial 76, [0, 93, 44, 17, 65], ⟨239, true, (237381/1000000)⟩⟩, ⟨.polynomial 70, [15, 86, 47, 10, 66], ⟨45, true, (191689/1000000)⟩⟩, ⟨.polynomial 8, [17, 89, 96, 93, 68], ⟨146, true, (1841/10000)⟩⟩, ⟨.polynomial 10, [47, 84, 96, 92, 66], ⟨139, true, (59439/250000)⟩⟩, ⟨.polynomial 12, [106, 29, 16, 100, 80], ⟨147, true, (85003/500000)⟩⟩]
def state29 : List Endpoint := [⟨147, true, (85003/500000)⟩, ⟨139, true, (59439/250000)⟩, ⟨146, true, (1841/10000)⟩, ⟨45, true, (191689/1000000)⟩, ⟨239, true, (237381/1000000)⟩, ⟨234, true, (150321/1000000)⟩, ⟨36, true, (158461/1000000)⟩, ⟨28, true, (1911/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 13, [17, 83, 33, 84, 72], ⟨179, true, (166403/1000000)⟩⟩, ⟨.polynomial 15, [8, 11, 22, 103, 65], ⟨38, true, (12211/100000)⟩⟩, ⟨.polynomial 16, [18, 85, 23, 86, 61], ⟨78, true, (169279/1000000)⟩⟩, ⟨.polynomial 71, [105, 51, 15, 13, 67], ⟨138, true, (38213/200000)⟩⟩, ⟨.polynomial 58, [54, 50, 25, 92, 80], ⟨589, true, (15077/100000)⟩⟩, ⟨.polynomial 17, [54, 111, 97, 13, 104, 113, 80], ⟨236, true, (3469/20000)⟩⟩, ⟨.polynomial 18, [20, 111, 96, 116, 26, 112, 74], ⟨46, true, (6529/50000)⟩⟩, ⟨.polynomial 19, [21, 24, 97, 38, 20, 114, 77], ⟨57, true, (172483/1000000)⟩⟩]
def state30 : List Endpoint := [⟨57, true, (172483/1000000)⟩, ⟨46, true, (6529/50000)⟩, ⟨236, true, (3469/20000)⟩, ⟨589, true, (15077/100000)⟩, ⟨138, true, (38213/200000)⟩, ⟨78, true, (169279/1000000)⟩, ⟨38, true, (12211/100000)⟩, ⟨179, true, (166403/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 72, [102, 111, 100, 58, 52, 112, 85], ⟨156, true, (5999/40000)⟩⟩, ⟨.polynomial 59, [12, 106, 97, 119, 59, 50, 85], ⟨256, true, (38829/200000)⟩⟩, ⟨.polynomial 20, [116, 11, 113, 104, 60, 102, 88], ⟨569, true, (84123/500000)⟩⟩, ⟨.polynomial 60, [6, 118, 32, 43, 61, 39, 85], ⟨479, true, (80959/500000)⟩⟩, ⟨.polynomial 73, [61, 40, 8, 113, 114, 12, 78], ⟨347, true, (12107/125000)⟩⟩, ⟨.polynomial 22, [11, 98, 23, 118, 34, 105, 90], ⟨168, true, (128987/1000000)⟩⟩, ⟨.polynomial 23, [33, 98, 115, 30, 121, 26, 75], ⟨27, true, (28997/200000)⟩⟩, ⟨.polynomial 62, [64, 57, 11, 112, 117, 100, 81], ⟨369, true, (99231/500000)⟩⟩]
def state31 : List Endpoint := [⟨369, true, (99231/500000)⟩, ⟨27, true, (28997/200000)⟩, ⟨168, true, (128987/1000000)⟩, ⟨347, true, (12107/125000)⟩, ⟨479, true, (80959/500000)⟩, ⟨569, true, (84123/500000)⟩, ⟨256, true, (38829/200000)⟩, ⟨156, true, (5999/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨369, true, (99231/500000)⟩, ⟨27, true, (28997/200000)⟩, ⟨168, true, (128987/1000000)⟩, ⟨347, true, (12107/125000)⟩, ⟨479, true, (80959/500000)⟩, ⟨569, true, (84123/500000)⟩, ⟨256, true, (38829/200000)⟩, ⟨156, true, (5999/40000)⟩, ⟨57, true, (172483/1000000)⟩, ⟨46, true, (6529/50000)⟩, ⟨236, true, (3469/20000)⟩, ⟨138, true, (38213/200000)⟩, ⟨78, true, (169279/1000000)⟩, ⟨38, true, (12211/100000)⟩, ⟨179, true, (166403/1000000)⟩, ⟨147, true, (85003/500000)⟩, ⟨146, true, (1841/10000)⟩, ⟨45, true, (191689/1000000)⟩, ⟨239, true, (237381/1000000)⟩, ⟨234, true, (150321/1000000)⟩, ⟨36, true, (158461/1000000)⟩, ⟨28, true, (1911/15625)⟩, ⟨468, true, (33901/100000)⟩, ⟨389, true, (151041/500000)⟩, ⟨359, true, (344011/1000000)⟩, ⟨245, true, (483/1600)⟩, ⟨235, true, (170577/500000)⟩, ⟨124, true, (179513/250000)⟩, ⟨89, true, (716407/1000000)⟩, ⟨289, true, (457987/1000000)⟩, ⟨259, true, (265083/1000000)⟩, ⟨37, true, (20441/100000)⟩, ⟨367, true, (727/5000)⟩, ⟨478, true, (24921/200000)⟩, ⟨127, true, (87113/250000)⟩, ⟨457, true, (927/8000)⟩, ⟨378, true, (58041/500000)⟩, ⟨123, true, (179589/500000)⟩, ⟨59, true, (353983/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 36, 37, 39, 40, 42, 43, 44, 46, 48, 51, 65, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 74, [17, 64, 69, 12, 38, 33, 57], ⟨578, true, (96247/1000000)⟩⟩, ⟨.polynomial 25, [20, 66, 28, 37, 38, 34, 45], ⟨278, true, (163601/1000000)⟩⟩, ⟨.polynomial 26, [3, 89, 84], ⟨24, true, (66197/200000)⟩⟩, ⟨.polynomial 27, [23, 88, 76], ⟨13, true, (344461/1000000)⟩⟩, ⟨.polynomial 28, [24, 88, 4], ⟨39, true, (449923/1000000)⟩⟩, ⟨.polynomial 29, [14, 90, 21], ⟨14, true, (1274/3125)⟩⟩, ⟨.polynomial 31, [93, 18, 39], ⟨48, true, (96721/250000)⟩⟩, ⟨.polynomial 32, [93, 91, 12], ⟨59, true, (177123/500000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (177123/500000)⟩, ⟨48, true, (96721/250000)⟩, ⟨14, true, (1274/3125)⟩, ⟨39, true, (449923/1000000)⟩, ⟨13, true, (344461/1000000)⟩, ⟨24, true, (66197/200000)⟩, ⟨278, true, (163601/1000000)⟩, ⟨578, true, (96247/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 63, [16, 20, 7], ⟨58, true, (438009/1000000)⟩⟩, ⟨.polynomial 35, [19, 89, 82], ⟨123, true, (7189/20000)⟩⟩, ⟨.polynomial 64, [16, 90, 17], ⟨125, true, (1366/3125)⟩⟩, ⟨.polynomial 65, [92, 9, 10], ⟨258, true, (22053/62500)⟩⟩, ⟨.polynomial 36, [27, 45, 77], ⟨148, true, (387611/1000000)⟩⟩, ⟨.polynomial 37, [78, 27, 77], ⟨189, true, (352403/1000000)⟩⟩, ⟨.polynomial 38, [7, 77], ⟨248, true, (153259/1000000)⟩⟩, ⟨.polynomial 66, [49, 61], ⟨279, true, (188989/1000000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (188989/1000000)⟩, ⟨248, true, (153259/1000000)⟩, ⟨189, true, (352403/1000000)⟩, ⟨148, true, (387611/1000000)⟩, ⟨258, true, (22053/62500)⟩, ⟨125, true, (1366/3125)⟩, ⟨123, true, (7189/20000)⟩, ⟨58, true, (438009/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 43, [3, 56], ⟨489, true, (156197/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [80, 99, 104, 18, 9, 47, 86], ⟨579, true, (39559/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 96, 102, 108, 106, 44, 42], ⟨356, true, (39419/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [80, 97, 103, 109, 36, 44, 88], ⟨456, true, (154577/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [80, 23, 107, 51, 106, 1, 0], ⟨567, true, (143119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 94, 106, 41, 33, 57, 86], ⟨678, true, (107277/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 95, 107, 42, 50, 45, 8], ⟨689, true, (18697/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 30, 108, 109, 20, 48, 50], ⟨246, true, (46053/125000)⟩⟩]
def state34 : List Endpoint := [⟨246, true, (46053/125000)⟩, ⟨689, true, (18697/50000)⟩, ⟨678, true, (107277/1000000)⟩, ⟨567, true, (143119/1000000)⟩, ⟨456, true, (154577/1000000)⟩, ⟨356, true, (39419/100000)⟩, ⟨579, true, (39559/250000)⟩, ⟨489, true, (156197/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [80, 31, 109, 110, 111, 59, 39], ⟨467, true, (13419/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [79, 30, 109, 111, 113, 20], ⟨36, true, (158877/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [80, 31, 110, 112, 17, 54], ⟨68, true, (87079/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [81, 32, 111, 113, 48, 15, 56], ⟨268, true, (103863/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [80, 101, 108, 38, 17, 103], ⟨156, true, (30027/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 33, 13, 111, 112, 105, 52], ⟨378, true, (11611/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [78, 29, 28, 111, 120, 116, 3], ⟨67, true, (102479/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [79, 30, 29, 112, 120, 23, 59], ⟨79, true, (21597/62500)⟩⟩]
def state35 : List Endpoint := [⟨79, true, (21597/62500)⟩, ⟨67, true, (102479/1000000)⟩, ⟨378, true, (11611/100000)⟩, ⟨156, true, (30027/200000)⟩, ⟨268, true, (103863/500000)⟩, ⟨68, true, (87079/500000)⟩, ⟨36, true, (158877/1000000)⟩, ⟨467, true, (13419/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [78, 98, 110, 112, 115, 43, 55], ⟨368, true, (30803/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [78, 97, 17, 31, 58, 103, 102], ⟨457, true, (57951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [77, 38, 106, 37, 24, 61, 113], ⟨127, true, (43587/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [78, 39, 107, 38, 108, 51, 101], ⟨167, true, (103963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [75, 15, 68, 110, 112, 106, 58], ⟨478, true, (62449/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [78, 102, 36, 105, 18, 110, 4], ⟨367, true, (14569/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [78, 102, 52, 103, 34, 51, 33], ⟨37, true, (205883/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [79, 103, 53, 104, 29, 122, 57], ⟨237, true, (155557/1000000)⟩⟩]
def state36 : List Endpoint := [⟨237, true, (155557/1000000)⟩, ⟨37, true, (205883/1000000)⟩, ⟨367, true, (14569/100000)⟩, ⟨478, true, (62449/500000)⟩, ⟨167, true, (103963/1000000)⟩, ⟨127, true, (43587/125000)⟩, ⟨457, true, (57951/500000)⟩, ⟨368, true, (30803/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨237, true, (155557/1000000)⟩, ⟨37, true, (205883/1000000)⟩, ⟨367, true, (14569/100000)⟩, ⟨478, true, (62449/500000)⟩, ⟨167, true, (103963/1000000)⟩, ⟨127, true, (43587/125000)⟩, ⟨457, true, (57951/500000)⟩, ⟨79, true, (21597/62500)⟩, ⟨67, true, (102479/1000000)⟩, ⟨378, true, (11611/100000)⟩, ⟨156, true, (30027/200000)⟩, ⟨268, true, (103863/500000)⟩, ⟨68, true, (87079/500000)⟩, ⟨36, true, (158877/1000000)⟩, ⟨467, true, (13419/125000)⟩, ⟨246, true, (46053/125000)⟩, ⟨689, true, (18697/50000)⟩, ⟨678, true, (107277/1000000)⟩, ⟨579, true, (39559/250000)⟩, ⟨489, true, (156197/1000000)⟩, ⟨248, true, (153259/1000000)⟩, ⟨189, true, (352403/1000000)⟩, ⟨123, true, (7189/20000)⟩, ⟨59, true, (177123/500000)⟩, ⟨14, true, (1274/3125)⟩, ⟨24, true, (66197/200000)⟩, ⟨369, true, (99231/500000)⟩, ⟨27, true, (28997/200000)⟩, ⟨168, true, (128987/1000000)⟩, ⟨256, true, (38829/200000)⟩, ⟨38, true, (12211/100000)⟩, ⟨124, true, (179513/250000)⟩, ⟨89, true, (716407/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 30, 32, 34, 37, 40, 41, 42, 46, 53, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 44, [23, 55], ⟨259, true, (829/3125)⟩⟩, ⟨.polynomial 45, [33, 56], ⟨289, true, (458537/1000000)⟩⟩, ⟨.polynomial 75, [33, 42], ⟨249, true, (228781/500000)⟩⟩, ⟨.polynomial 47, [11, 20], ⟨89, true, (358303/500000)⟩⟩, ⟨.polynomial 48, [18, 8], ⟨124, true, (143633/200000)⟩⟩, ⟨.polynomial 50, [18, 83, 31], ⟨39, true, (450339/1000000)⟩⟩, ⟨.polynomial 51, [85, 14, 10], ⟨17, true, (149721/500000)⟩⟩, ⟨.polynomial 67, [86, 19, 35], ⟨18, true, (79229/200000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (79229/200000)⟩, ⟨17, true, (149721/500000)⟩, ⟨39, true, (450339/1000000)⟩, ⟨124, true, (143633/200000)⟩, ⟨89, true, (358303/500000)⟩, ⟨249, true, (228781/500000)⟩, ⟨289, true, (458537/1000000)⟩, ⟨259, true, (829/3125)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 52, [8, 83, 76], ⟨235, true, (341557/1000000)⟩⟩, ⟨.polynomial 53, [85, 84, 15], ⟨245, true, (150951/500000)⟩⟩, ⟨.polynomial 68, [39, 84, 20], ⟨125, true, (2733/6250)⟩⟩, ⟨.polynomial 1, [85, 22, 39], ⟨128, true, (429713/1000000)⟩⟩, ⟨.polynomial 54, [80, 78, 30], ⟨359, true, (86059/250000)⟩⟩, ⟨.polynomial 55, [22, 79, 71], ⟨389, true, (30211/100000)⟩⟩, ⟨.polynomial 69, [28, 17, 31], ⟨468, true, (339527/1000000)⟩⟩, ⟨.polynomial 2, [100, 38, 98, 97, 67], ⟨25, true, (7647/31250)⟩⟩]
def state38 : List Endpoint := [⟨25, true, (7647/31250)⟩, ⟨468, true, (339527/1000000)⟩, ⟨389, true, (30211/100000)⟩, ⟨359, true, (86059/250000)⟩, ⟨128, true, (429713/1000000)⟩, ⟨125, true, (2733/6250)⟩, ⟨245, true, (150951/500000)⟩, ⟨235, true, (341557/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 3, [101, 12, 99, 46, 68], ⟨28, true, (61233/500000)⟩⟩, ⟨.polynomial 4, [99, 95, 11, 97, 65], ⟨36, true, (7947/50000)⟩⟩, ⟨.polynomial 56, [40, 38, 95, 13, 59], ⟨234, true, (75347/500000)⟩⟩, ⟨.polynomial 76, [0, 92, 41, 16, 64], ⟨239, true, (118891/500000)⟩⟩, ⟨.polynomial 70, [45, 85, 44, 10, 65], ⟨45, true, (47957/250000)⟩⟩, ⟨.polynomial 8, [16, 88, 95, 92, 67], ⟨146, true, (184117/1000000)⟩⟩, ⟨.polynomial 9, [11, 89, 96, 91, 68], ⟨156, true, (75079/500000)⟩⟩, ⟨.polynomial 10, [45, 84, 96, 92, 66], ⟨139, true, (237787/1000000)⟩⟩]
def state39 : List Endpoint := [⟨139, true, (237787/1000000)⟩, ⟨156, true, (75079/500000)⟩, ⟨146, true, (184117/1000000)⟩, ⟨45, true, (47957/250000)⟩, ⟨239, true, (118891/500000)⟩, ⟨234, true, (75347/500000)⟩, ⟨36, true, (7947/50000)⟩, ⟨28, true, (61233/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 12, [105, 29, 17, 100, 80], ⟨147, true, (170093/1000000)⟩⟩, ⟨.polynomial 13, [18, 83, 32, 84, 72], ⟨179, true, (33299/200000)⟩⟩, ⟨.polynomial 15, [9, 12, 22, 103, 65], ⟨38, true, (61097/500000)⟩⟩, ⟨.polynomial 16, [19, 85, 23, 86, 61], ⟨78, true, (84719/500000)⟩⟩, ⟨.polynomial 71, [105, 49, 16, 14, 67], ⟨138, true, (191697/1000000)⟩⟩, ⟨.polynomial 58, [52, 48, 25, 92, 80], ⟨589, true, (30227/200000)⟩⟩, ⟨.polynomial 17, [52, 110, 97, 14, 104, 112, 80], ⟨236, true, (86747/500000)⟩⟩, ⟨.polynomial 18, [21, 110, 96, 115, 26, 111, 74], ⟨46, true, (32649/250000)⟩⟩]
def state40 : List Endpoint := [⟨46, true, (32649/250000)⟩, ⟨236, true, (86747/500000)⟩, ⟨589, true, (30227/200000)⟩, ⟨138, true, (191697/1000000)⟩, ⟨78, true, (84719/500000)⟩, ⟨38, true, (61097/500000)⟩, ⟨179, true, (33299/200000)⟩, ⟨147, true, (170093/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 19, [22, 25, 97, 59, 21, 113, 77], ⟨57, true, (86433/500000)⟩⟩, ⟨.polynomial 59, [12, 105, 96, 117, 56, 48, 84], ⟨256, true, (194533/1000000)⟩⟩, ⟨.polynomial 20, [114, 10, 112, 103, 57, 101, 87], ⟨569, true, (5259/31250)⟩⟩, ⟨.polynomial 60, [5, 116, 31, 41, 58, 38, 84], ⟨479, true, (81081/500000)⟩⟩, ⟨.polynomial 73, [58, 39, 7, 112, 113, 11, 77], ⟨347, true, (97111/1000000)⟩⟩, ⟨.polynomial 22, [10, 97, 23, 116, 33, 104, 89], ⟨168, true, (64511/500000)⟩⟩, ⟨.polynomial 23, [63, 97, 114, 30, 119, 26, 74], ⟨27, true, (36337/250000)⟩⟩, ⟨.polynomial 62, [61, 55, 10, 111, 116, 99, 80], ⟨369, true, (198929/1000000)⟩⟩]
def state41 : List Endpoint := [⟨369, true, (198929/1000000)⟩, ⟨27, true, (36337/250000)⟩, ⟨168, true, (64511/500000)⟩, ⟨347, true, (97111/1000000)⟩, ⟨479, true, (81081/500000)⟩, ⟨569, true, (5259/31250)⟩, ⟨256, true, (194533/1000000)⟩, ⟨57, true, (86433/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨369, true, (198929/1000000)⟩, ⟨27, true, (36337/250000)⟩, ⟨168, true, (64511/500000)⟩, ⟨347, true, (97111/1000000)⟩, ⟨479, true, (81081/500000)⟩, ⟨569, true, (5259/31250)⟩, ⟨256, true, (194533/1000000)⟩, ⟨57, true, (86433/500000)⟩, ⟨46, true, (32649/250000)⟩, ⟨236, true, (86747/500000)⟩, ⟨138, true, (191697/1000000)⟩, ⟨78, true, (84719/500000)⟩, ⟨38, true, (61097/500000)⟩, ⟨179, true, (33299/200000)⟩, ⟨147, true, (170093/1000000)⟩, ⟨156, true, (75079/500000)⟩, ⟨146, true, (184117/1000000)⟩, ⟨45, true, (47957/250000)⟩, ⟨239, true, (118891/500000)⟩, ⟨234, true, (75347/500000)⟩, ⟨36, true, (7947/50000)⟩, ⟨28, true, (61233/500000)⟩, ⟨468, true, (339527/1000000)⟩, ⟨389, true, (30211/100000)⟩, ⟨359, true, (86059/250000)⟩, ⟨245, true, (150951/500000)⟩, ⟨235, true, (341557/1000000)⟩, ⟨124, true, (143633/200000)⟩, ⟨89, true, (358303/500000)⟩, ⟨289, true, (458537/1000000)⟩, ⟨259, true, (829/3125)⟩, ⟨37, true, (205883/1000000)⟩, ⟨367, true, (14569/100000)⟩, ⟨478, true, (62449/500000)⟩, ⟨127, true, (43587/125000)⟩, ⟨457, true, (57951/500000)⟩, ⟨378, true, (11611/100000)⟩, ⟨123, true, (7189/20000)⟩, ⟨59, true, (177123/500000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 35, 36, 38, 39, 41, 42, 43, 45, 46, 49, 62, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [17, 64, 69, 11, 38, 33, 57], ⟨578, true, (1929/20000)⟩⟩, ⟨.polynomial 25, [20, 66, 28, 37, 38, 34, 45], ⟨278, true, (512/3125)⟩⟩, ⟨.polynomial 26, [3, 89, 84], ⟨24, true, (82837/250000)⟩⟩, ⟨.polynomial 27, [23, 88, 76], ⟨13, true, (17247/50000)⟩⟩, ⟨.polynomial 28, [24, 88, 4], ⟨39, true, (450869/1000000)⟩⟩, ⟨.polynomial 29, [13, 90, 21], ⟨14, true, (407713/1000000)⟩⟩, ⟨.polynomial 31, [93, 17, 39], ⟨48, true, (48417/125000)⟩⟩, ⟨.polynomial 32, [93, 91, 12], ⟨59, true, (22143/62500)⟩⟩]
def state42 : List Endpoint := [⟨59, true, (22143/62500)⟩, ⟨48, true, (48417/125000)⟩, ⟨14, true, (407713/1000000)⟩, ⟨39, true, (450869/1000000)⟩, ⟨13, true, (17247/50000)⟩, ⟨24, true, (82837/250000)⟩, ⟨278, true, (512/3125)⟩, ⟨578, true, (1929/20000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [15, 19, 7], ⟨58, true, (219377/500000)⟩⟩, ⟨.polynomial 35, [18, 89, 82], ⟨123, true, (179747/500000)⟩⟩, ⟨.polynomial 64, [16, 90, 25], ⟨125, true, (437691/1000000)⟩⟩, ⟨.polynomial 65, [92, 9, 10], ⟨258, true, (35329/100000)⟩⟩, ⟨.polynomial 36, [26, 45, 77], ⟨148, true, (387991/1000000)⟩⟩, ⟨.polynomial 37, [78, 26, 77], ⟨189, true, (70499/200000)⟩⟩, ⟨.polynomial 38, [7, 77], ⟨248, true, (76719/500000)⟩⟩, ⟨.polynomial 66, [49, 61], ⟨279, true, (189121/1000000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (189121/1000000)⟩, ⟨248, true, (76719/500000)⟩, ⟨189, true, (70499/200000)⟩, ⟨148, true, (387991/1000000)⟩, ⟨258, true, (35329/100000)⟩, ⟨125, true, (437691/1000000)⟩, ⟨123, true, (179747/500000)⟩, ⟨58, true, (219377/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 43, [3, 56], ⟨489, true, (3127/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [80, 99, 104, 18, 9, 47, 86], ⟨579, true, (2473/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 96, 102, 108, 106, 44, 42], ⟨356, true, (394477/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [80, 97, 103, 109, 36, 44, 88], ⟨456, true, (15461/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [80, 23, 107, 51, 106, 1, 0], ⟨567, true, (143273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 94, 106, 41, 32, 57, 86], ⟨678, true, (13413/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 95, 107, 42, 50, 45, 8], ⟨689, true, (74809/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 38, 108, 109, 20, 48, 50], ⟨246, true, (368549/1000000)⟩⟩]
def state44 : List Endpoint := [⟨246, true, (368549/1000000)⟩, ⟨689, true, (74809/200000)⟩, ⟨678, true, (13413/125000)⟩, ⟨567, true, (143273/1000000)⟩, ⟨456, true, (15461/100000)⟩, ⟨356, true, (394477/1000000)⟩, ⟨579, true, (2473/15625)⟩, ⟨489, true, (3127/20000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [80, 39, 109, 110, 111, 59, 38], ⟨467, true, (107369/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [79, 30, 109, 111, 113, 20], ⟨36, true, (7951/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [80, 31, 110, 112, 17, 54], ⟨68, true, (174301/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [81, 32, 111, 113, 48, 15, 56], ⟨268, true, (207989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [80, 101, 108, 37, 17, 103], ⟨156, true, (150219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 33, 13, 111, 112, 105, 52], ⟨378, true, (116113/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [78, 29, 28, 111, 120, 116, 3], ⟨67, true, (3203/31250)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [79, 30, 29, 112, 120, 23, 59], ⟨79, true, (345607/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (345607/1000000)⟩, ⟨67, true, (3203/31250)⟩, ⟨378, true, (116113/1000000)⟩, ⟨156, true, (150219/1000000)⟩, ⟨268, true, (207989/1000000)⟩, ⟨68, true, (174301/1000000)⟩, ⟨36, true, (7951/50000)⟩, ⟨467, true, (107369/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [78, 98, 110, 112, 115, 42, 55], ⟨368, true, (77073/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [78, 97, 17, 31, 58, 103, 102], ⟨457, true, (23181/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [77, 38, 106, 37, 24, 61, 113], ⟨127, true, (43593/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [78, 39, 107, 38, 108, 51, 101], ⟨167, true, (20793/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [75, 15, 68, 110, 112, 106, 58], ⟨478, true, (24993/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [78, 102, 36, 105, 18, 110, 4], ⟨367, true, (72881/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [78, 102, 51, 103, 34, 50, 33], ⟨37, true, (103079/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [79, 103, 52, 104, 29, 122, 57], ⟨237, true, (19453/125000)⟩⟩]
def state46 : List Endpoint := [⟨237, true, (19453/125000)⟩, ⟨37, true, (103079/500000)⟩, ⟨367, true, (72881/500000)⟩, ⟨478, true, (24993/200000)⟩, ⟨167, true, (20793/200000)⟩, ⟨127, true, (43593/125000)⟩, ⟨457, true, (23181/200000)⟩, ⟨368, true, (77073/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨237, true, (19453/125000)⟩, ⟨37, true, (103079/500000)⟩, ⟨367, true, (72881/500000)⟩, ⟨478, true, (24993/200000)⟩, ⟨167, true, (20793/200000)⟩, ⟨127, true, (43593/125000)⟩, ⟨457, true, (23181/200000)⟩, ⟨79, true, (345607/1000000)⟩, ⟨67, true, (3203/31250)⟩, ⟨378, true, (116113/1000000)⟩, ⟨156, true, (150219/1000000)⟩, ⟨268, true, (207989/1000000)⟩, ⟨68, true, (174301/1000000)⟩, ⟨36, true, (7951/50000)⟩, ⟨467, true, (107369/1000000)⟩, ⟨246, true, (368549/1000000)⟩, ⟨689, true, (74809/200000)⟩, ⟨678, true, (13413/125000)⟩, ⟨579, true, (2473/15625)⟩, ⟨489, true, (3127/20000)⟩, ⟨248, true, (76719/500000)⟩, ⟨189, true, (70499/200000)⟩, ⟨123, true, (179747/500000)⟩, ⟨59, true, (22143/62500)⟩, ⟨14, true, (407713/1000000)⟩, ⟨24, true, (82837/250000)⟩, ⟨369, true, (198929/1000000)⟩, ⟨27, true, (36337/250000)⟩, ⟨168, true, (64511/500000)⟩, ⟨256, true, (194533/1000000)⟩, ⟨38, true, (61097/500000)⟩, ⟨124, true, (143633/200000)⟩, ⟨89, true, (358303/500000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨148, false, (185049/250000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨78, false, (90069422073/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 30, 32, 34, 37, 40, 41, 42, 46, 52, 67, 68, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 44, [23, 54], ⟨259, true, (265311/1000000)⟩⟩, ⟨.polynomial 45, [33, 55], ⟨289, true, (57333/125000)⟩⟩, ⟨.polynomial 75, [33, 42], ⟨249, true, (228817/500000)⟩⟩, ⟨.polynomial 47, [11, 20], ⟨89, true, (14333/20000)⟩⟩, ⟨.polynomial 48, [18, 8], ⟨124, true, (89773/125000)⟩⟩, ⟨.polynomial 50, [18, 82, 31], ⟨39, true, (450949/1000000)⟩⟩, ⟨.polynomial 51, [84, 14, 10], ⟨17, true, (299461/1000000)⟩⟩, ⟨.polynomial 67, [85, 19, 35], ⟨18, true, (396323/1000000)⟩⟩]
def state47 : List Endpoint := [⟨18, true, (396323/1000000)⟩, ⟨17, true, (299461/1000000)⟩, ⟨39, true, (450949/1000000)⟩, ⟨124, true, (89773/125000)⟩, ⟨89, true, (14333/20000)⟩, ⟨249, true, (228817/500000)⟩, ⟨289, true, (57333/125000)⟩, ⟨259, true, (265311/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [8, 82, 75], ⟨235, true, (42703/125000)⟩⟩, ⟨.polynomial 53, [84, 83, 15], ⟨245, true, (60381/200000)⟩⟩, ⟨.polynomial 68, [39, 83, 20], ⟨125, true, (54719/125000)⟩⟩, ⟨.polynomial 1, [84, 22, 39], ⟨128, true, (430011/1000000)⟩⟩, ⟨.polynomial 54, [79, 77, 30], ⟨359, true, (21517/62500)⟩⟩, ⟨.polynomial 55, [22, 78, 70], ⟨389, true, (302113/1000000)⟩⟩, ⟨.polynomial 69, [28, 17, 31], ⟨468, true, (169819/500000)⟩⟩, ⟨.polynomial 2, [99, 38, 97, 96, 66], ⟨25, true, (244709/1000000)⟩⟩]
def state48 : List Endpoint := [⟨25, true, (244709/1000000)⟩, ⟨468, true, (169819/500000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨359, true, (21517/62500)⟩, ⟨128, true, (430011/1000000)⟩, ⟨125, true, (54719/125000)⟩, ⟨245, true, (60381/200000)⟩, ⟨235, true, (42703/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 3, [100, 12, 98, 46, 67], ⟨28, true, (122499/1000000)⟩⟩, ⟨.polynomial 4, [98, 94, 11, 96, 64], ⟨36, true, (19879/125000)⟩⟩, ⟨.polynomial 56, [40, 38, 94, 13, 59], ⟨234, true, (30157/200000)⟩⟩, ⟨.polynomial 76, [0, 91, 41, 16, 63], ⟨239, true, (29733/125000)⟩⟩, ⟨.polynomial 70, [45, 84, 44, 10, 64], ⟨45, true, (23987/125000)⟩⟩, ⟨.polynomial 8, [16, 87, 94, 91, 66], ⟨146, true, (4603/25000)⟩⟩, ⟨.polynomial 9, [11, 88, 95, 90, 67], ⟨156, true, (37557/250000)⟩⟩, ⟨.polynomial 10, [45, 83, 95, 91, 66], ⟨139, true, (7431/31250)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (7431/31250)⟩, ⟨156, true, (37557/250000)⟩, ⟨146, true, (4603/25000)⟩, ⟨45, true, (23987/125000)⟩, ⟨239, true, (29733/125000)⟩, ⟨234, true, (30157/200000)⟩, ⟨36, true, (19879/125000)⟩, ⟨28, true, (122499/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 12, [104, 29, 17, 99, 79], ⟨147, true, (170111/1000000)⟩⟩, ⟨.polynomial 13, [18, 82, 32, 83, 71], ⟨179, true, (83257/500000)⟩⟩, ⟨.polynomial 15, [9, 12, 22, 102, 65], ⟨38, true, (122211/1000000)⟩⟩, ⟨.polynomial 16, [19, 84, 23, 85, 61], ⟨78, true, (2648/15625)⟩⟩, ⟨.polynomial 71, [104, 49, 16, 14, 67], ⟨138, true, (38363/200000)⟩⟩, ⟨.polynomial 58, [52, 48, 25, 91, 79], ⟨589, true, (30243/200000)⟩⟩, ⟨.polynomial 17, [52, 109, 96, 14, 103, 111, 79], ⟨236, true, (173501/1000000)⟩⟩, ⟨.polynomial 18, [21, 109, 95, 114, 26, 110, 74], ⟨46, true, (65299/500000)⟩⟩]
def state50 : List Endpoint := [⟨46, true, (65299/500000)⟩, ⟨236, true, (173501/1000000)⟩, ⟨589, true, (30243/200000)⟩, ⟨138, true, (38363/200000)⟩, ⟨78, true, (2648/15625)⟩, ⟨38, true, (122211/1000000)⟩, ⟨179, true, (83257/500000)⟩, ⟨147, true, (170111/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 19, [22, 25, 96, 59, 21, 112, 76], ⟨57, true, (172979/1000000)⟩⟩, ⟨.polynomial 59, [12, 104, 95, 116, 56, 48, 83], ⟨256, true, (38923/200000)⟩⟩, ⟨.polynomial 20, [113, 10, 111, 102, 57, 100, 86], ⟨569, true, (33659/200000)⟩⟩, ⟨.polynomial 60, [5, 115, 31, 41, 58, 38, 83], ⟨479, true, (40553/250000)⟩⟩, ⟨.polynomial 73, [58, 39, 7, 111, 112, 11, 77], ⟨347, true, (97163/1000000)⟩⟩, ⟨.polynomial 22, [10, 96, 23, 115, 33, 103, 88], ⟨168, true, (129029/1000000)⟩⟩, ⟨.polynomial 23, [63, 96, 113, 30, 118, 26, 74], ⟨27, true, (145453/1000000)⟩⟩, ⟨.polynomial 62, [61, 55, 10, 110, 115, 98, 80], ⟨369, true, (19901/100000)⟩⟩]
def state51 : List Endpoint := [⟨369, true, (19901/100000)⟩, ⟨27, true, (145453/1000000)⟩, ⟨168, true, (129029/1000000)⟩, ⟨347, true, (97163/1000000)⟩, ⟨479, true, (40553/250000)⟩, ⟨569, true, (33659/200000)⟩, ⟨256, true, (38923/200000)⟩, ⟨57, true, (172979/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨369, true, (19901/100000)⟩, ⟨27, true, (145453/1000000)⟩, ⟨168, true, (129029/1000000)⟩, ⟨347, true, (97163/1000000)⟩, ⟨479, true, (40553/250000)⟩, ⟨569, true, (33659/200000)⟩, ⟨256, true, (38923/200000)⟩, ⟨57, true, (172979/1000000)⟩, ⟨46, true, (65299/500000)⟩, ⟨236, true, (173501/1000000)⟩, ⟨138, true, (38363/200000)⟩, ⟨78, true, (2648/15625)⟩, ⟨38, true, (122211/1000000)⟩, ⟨179, true, (83257/500000)⟩, ⟨147, true, (170111/1000000)⟩, ⟨156, true, (37557/250000)⟩, ⟨146, true, (4603/25000)⟩, ⟨45, true, (23987/125000)⟩, ⟨239, true, (29733/125000)⟩, ⟨234, true, (30157/200000)⟩, ⟨36, true, (19879/125000)⟩, ⟨28, true, (122499/1000000)⟩, ⟨468, true, (169819/500000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨359, true, (21517/62500)⟩, ⟨245, true, (60381/200000)⟩, ⟨235, true, (42703/125000)⟩, ⟨124, true, (89773/125000)⟩, ⟨89, true, (14333/20000)⟩, ⟨289, true, (57333/125000)⟩, ⟨259, true, (265311/1000000)⟩, ⟨37, true, (103079/500000)⟩, ⟨367, true, (72881/500000)⟩, ⟨478, true, (24993/200000)⟩, ⟨457, true, (23181/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨123, true, (179747/500000)⟩, ⟨59, true, (22143/62500)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (240358356297/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 35, 36, 38, 39, 41, 42, 43, 46, 49, 62, 63, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 74, [17, 59, 64, 11, 37, 33, 52], ⟨578, true, (48249/500000)⟩⟩, ⟨.polynomial 25, [20, 61, 28, 36, 37, 34, 43], ⟨278, true, (10243/62500)⟩⟩, ⟨.polynomial 26, [3, 83, 78], ⟨24, true, (331453/1000000)⟩⟩, ⟨.polynomial 27, [23, 82, 71], ⟨13, true, (43129/125000)⟩⟩, ⟨.polynomial 28, [24, 82, 4], ⟨39, true, (225521/500000)⟩⟩, ⟨.polynomial 29, [13, 84, 21], ⟨14, true, (203859/500000)⟩⟩, ⟨.polynomial 31, [87, 17, 39], ⟨48, true, (387437/1000000)⟩⟩, ⟨.polynomial 32, [87, 85, 12], ⟨59, true, (70859/200000)⟩⟩]
def state52 : List Endpoint := [⟨59, true, (70859/200000)⟩, ⟨48, true, (387437/1000000)⟩, ⟨14, true, (203859/500000)⟩, ⟨39, true, (225521/500000)⟩, ⟨13, true, (43129/125000)⟩, ⟨24, true, (331453/1000000)⟩, ⟨278, true, (10243/62500)⟩, ⟨578, true, (48249/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 63, [15, 19, 7], ⟨58, true, (438949/1000000)⟩⟩, ⟨.polynomial 35, [18, 83, 77], ⟨123, true, (359501/1000000)⟩⟩, ⟨.polynomial 64, [16, 84, 25], ⟨125, true, (437843/1000000)⟩⟩, ⟨.polynomial 65, [86, 9, 10], ⟨258, true, (176693/500000)⟩⟩, ⟨.polynomial 37, [72, 25, 71], ⟨189, true, (176257/500000)⟩⟩, ⟨.polynomial 38, [6, 71], ⟨248, true, (76739/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [72, 90, 95, 15, 6, 44, 78], ⟨579, true, (158277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [71, 87, 93, 99, 97, 41, 39], ⟨356, true, (15781/40000)⟩⟩]
def state53 : List Endpoint := [⟨356, true, (15781/40000)⟩, ⟨579, true, (158277/1000000)⟩, ⟨248, true, (76739/500000)⟩, ⟨189, true, (176257/500000)⟩, ⟨258, true, (176693/500000)⟩, ⟨125, true, (437843/1000000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨58, true, (438949/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [72, 88, 94, 100, 33, 41, 80], ⟨456, true, (2416/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [72, 20, 98, 48, 97, 1, 0], ⟨567, true, (143303/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 86, 97, 38, 29, 53, 78], ⟨678, true, (10731/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [70, 34, 98, 99, 100, 53, 33], ⟨467, true, (26843/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [70, 25, 98, 100, 102, 15], ⟨36, true, (79523/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [71, 26, 99, 101, 12, 49], ⟨68, true, (174337/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [72, 27, 100, 102, 43, 10, 51], ⟨268, true, (104023/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [72, 91, 97, 32, 12, 93], ⟨156, true, (75121/500000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (75121/500000)⟩, ⟨268, true, (104023/500000)⟩, ⟨68, true, (174337/1000000)⟩, ⟨36, true, (79523/500000)⟩, ⟨467, true, (26843/250000)⟩, ⟨678, true, (10731/100000)⟩, ⟨567, true, (143303/1000000)⟩, ⟨456, true, (2416/15625)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [70, 23, 22, 99, 108, 104, 2], ⟨67, true, (41/400)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [69, 86, 97, 99, 102, 35, 48], ⟨368, true, (15417/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 30, 93, 29, 16, 53, 99], ⟨127, true, (348753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 31, 94, 30, 95, 43, 88], ⟨167, true, (51983/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 10, 60, 97, 99, 93, 50], ⟨478, true, (6249/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 89, 28, 92, 13, 97, 3], ⟨367, true, (5831/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [69, 89, 43, 90, 26, 42, 25], ⟨37, true, (206211/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [70, 90, 44, 91, 21, 108, 49], ⟨237, true, (77819/500000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (77819/500000)⟩, ⟨37, true, (206211/1000000)⟩, ⟨367, true, (5831/40000)⟩, ⟨478, true, (6249/50000)⟩, ⟨167, true, (51983/500000)⟩, ⟨127, true, (348753/1000000)⟩, ⟨368, true, (15417/100000)⟩, ⟨67, true, (41/400)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨237, true, (77819/500000)⟩, ⟨37, true, (206211/1000000)⟩, ⟨367, true, (5831/40000)⟩, ⟨478, true, (6249/50000)⟩, ⟨167, true, (51983/500000)⟩, ⟨127, true, (348753/1000000)⟩, ⟨67, true, (41/400)⟩, ⟨156, true, (75121/500000)⟩, ⟨268, true, (104023/500000)⟩, ⟨68, true, (174337/1000000)⟩, ⟨36, true, (79523/500000)⟩, ⟨467, true, (26843/250000)⟩, ⟨678, true, (10731/100000)⟩, ⟨579, true, (158277/1000000)⟩, ⟨248, true, (76739/500000)⟩, ⟨189, true, (176257/500000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨59, true, (70859/200000)⟩, ⟨14, true, (203859/500000)⟩, ⟨24, true, (331453/1000000)⟩, ⟨369, true, (19901/100000)⟩, ⟨27, true, (145453/1000000)⟩, ⟨168, true, (129029/1000000)⟩, ⟨256, true, (38923/200000)⟩, ⟨38, true, (122211/1000000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨245, true, (60381/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨27, false, (354374362913/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 22, 24, 26, 29, 32, 33, 34, 38, 44, 55, 57, 67, 70, 71, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 47, [6, 12], ⟨89, true, (35833/50000)⟩⟩, ⟨.polynomial 48, [12, 5], ⟨124, true, (179547/250000)⟩⟩, ⟨.polynomial 50, [12, 64, 22], ⟨39, true, (28191/62500)⟩⟩, ⟨.polynomial 51, [66, 9, 7], ⟨17, true, (149733/500000)⟩⟩, ⟨.polynomial 67, [67, 13, 26], ⟨18, true, (198183/500000)⟩⟩, ⟨.polynomial 52, [5, 64, 58], ⟨235, true, (170819/500000)⟩⟩, ⟨.polynomial 68, [29, 64, 13], ⟨125, true, (437857/1000000)⟩⟩, ⟨.polynomial 1, [65, 15, 29], ⟨128, true, (17203/40000)⟩⟩]
def state56 : List Endpoint := [⟨128, true, (17203/40000)⟩, ⟨125, true, (437857/1000000)⟩, ⟨235, true, (170819/500000)⟩, ⟨18, true, (198183/500000)⟩, ⟨17, true, (149733/500000)⟩, ⟨39, true, (28191/62500)⟩, ⟨124, true, (179547/250000)⟩, ⟨89, true, (35833/50000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 54, [61, 59, 21], ⟨359, true, (344277/1000000)⟩⟩, ⟨.polynomial 69, [20, 12, 21], ⟨468, true, (169831/500000)⟩⟩, ⟨.polynomial 2, [79, 27, 77, 76, 49], ⟨25, true, (24471/100000)⟩⟩, ⟨.polynomial 3, [80, 10, 78, 35, 50], ⟨28, true, (61253/500000)⟩⟩, ⟨.polynomial 4, [78, 74, 9, 76, 48], ⟨36, true, (19881/125000)⟩⟩, ⟨.polynomial 56, [29, 27, 74, 11, 45], ⟨234, true, (37701/250000)⟩⟩, ⟨.polynomial 70, [33, 64, 32, 40, 49], ⟨45, true, (95957/500000)⟩⟩, ⟨.polynomial 10, [31, 62, 72, 69, 49], ⟨139, true, (237793/1000000)⟩⟩]
def state57 : List Endpoint := [⟨139, true, (237793/1000000)⟩, ⟨45, true, (95957/500000)⟩, ⟨234, true, (37701/250000)⟩, ⟨36, true, (19881/125000)⟩, ⟨28, true, (61253/500000)⟩, ⟨25, true, (24471/100000)⟩, ⟨468, true, (169831/500000)⟩, ⟨359, true, (344277/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 12, [81, 21, 12, 76, 59], ⟨147, true, (85057/500000)⟩⟩, ⟨.polynomial 15, [5, 42, 16, 78, 48], ⟨38, true, (61107/500000)⟩⟩, ⟨.polynomial 16, [13, 62, 17, 63, 47], ⟨78, true, (4237/25000)⟩⟩, ⟨.polynomial 71, [80, 34, 11, 44, 50], ⟨138, true, (1199/6250)⟩⟩, ⟨.polynomial 17, [36, 84, 72, 9, 78, 86, 57], ⟨236, true, (86751/500000)⟩⟩, ⟨.polynomial 19, [47, 17, 71, 42, 14, 86, 56], ⟨57, true, (10813/62500)⟩⟩, ⟨.polynomial 20, [86, 6, 84, 76, 39, 74, 62], ⟨569, true, (21037/125000)⟩⟩, ⟨.polynomial 73, [39, 26, 3, 83, 84, 6, 55], ⟨347, true, (48587/500000)⟩⟩]
def state58 : List Endpoint := [⟨347, true, (48587/500000)⟩, ⟨569, true, (21037/125000)⟩, ⟨57, true, (10813/62500)⟩, ⟨236, true, (86751/500000)⟩, ⟨138, true, (1199/6250)⟩, ⟨78, true, (4237/25000)⟩, ⟨38, true, (61107/500000)⟩, ⟨147, true, (85057/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨347, true, (48587/500000)⟩, ⟨569, true, (21037/125000)⟩, ⟨57, true, (10813/62500)⟩, ⟨236, true, (86751/500000)⟩, ⟨78, true, (4237/25000)⟩, ⟨38, true, (61107/500000)⟩, ⟨45, true, (95957/500000)⟩, ⟨234, true, (37701/250000)⟩, ⟨36, true, (19881/125000)⟩, ⟨468, true, (169831/500000)⟩, ⟨359, true, (344277/1000000)⟩, ⟨235, true, (170819/500000)⟩, ⟨124, true, (179547/250000)⟩, ⟨89, true, (35833/50000)⟩, ⟨37, true, (206211/1000000)⟩, ⟨367, true, (5831/40000)⟩, ⟨478, true, (6249/50000)⟩, ⟨467, true, (26843/250000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨59, true, (70859/200000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨245, true, (60381/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 5, 6, 9, 10, 11, 14, 15, 18, 22, 23, 25, 26, 27, 35, 40, 41, 49, 50, 51, 52, 53, 54, 57, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 22, [5, 35, 20, 49, 13, 40, 29], ⟨168, true, (129031/1000000)⟩⟩, ⟨.polynomial 74, [7, 34, 38, 5, 20, 17, 29], ⟨578, true, (96509/1000000)⟩⟩, ⟨.polynomial 25, [9, 36, 14, 24, 20, 18, 27], ⟨278, true, (81949/500000)⟩⟩, ⟨.polynomial 32, [53, 51, 4], ⟨59, true, (44287/125000)⟩⟩, ⟨.polynomial 63, [6, 8, 2], ⟨58, true, (438997/1000000)⟩⟩, ⟨.polynomial 35, [8, 50, 45], ⟨123, true, (179751/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [38, 49, 54, 60, 58, 17, 16], ⟨356, true, (197267/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [39, 50, 55, 61, 13, 28, 44], ⟨456, true, (38657/250000)⟩⟩]
def state59 : List Endpoint := [⟨456, true, (38657/250000)⟩, ⟨356, true, (197267/500000)⟩, ⟨123, true, (179751/500000)⟩, ⟨58, true, (438997/1000000)⟩, ⟨59, true, (44287/125000)⟩, ⟨278, true, (81949/500000)⟩, ⟨578, true, (96509/1000000)⟩, ⟨168, true, (129031/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [39, 8, 59, 22, 58, 1, 0], ⟨567, true, (143309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [39, 49, 58, 17, 13, 31, 43], ⟨678, true, (107311/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [37, 11, 58, 60, 5, 23], ⟨68, true, (34869/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [37, 9, 8, 57, 65, 61, 0], ⟨67, true, (102501/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [35, 3, 27, 53, 54, 50, 21], ⟨478, true, (124983/1000000)⟩⟩, ⟨.polynomial 47, [1, 3], ⟨89, true, (358331/500000)⟩⟩, ⟨.polynomial 67, [63, 3, 13], ⟨18, true, (49547/125000)⟩⟩, ⟨.polynomial 69, [32, 2, 5], ⟨468, true, (169833/500000)⟩⟩]
def state60 : List Endpoint := [⟨468, true, (169833/500000)⟩, ⟨18, true, (49547/125000)⟩, ⟨89, true, (358331/500000)⟩, ⟨478, true, (124983/1000000)⟩, ⟨67, true, (102501/1000000)⟩, ⟨68, true, (34869/200000)⟩, ⟨678, true, (107311/1000000)⟩, ⟨567, true, (143309/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨468, true, (169833/500000)⟩, ⟨18, true, (49547/125000)⟩, ⟨89, true, (358331/500000)⟩, ⟨478, true, (124983/1000000)⟩, ⟨678, true, (107311/1000000)⟩, ⟨123, true, (179751/500000)⟩, ⟨59, true, (44287/125000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 6, 10, 12, 40, 49, 50, 52, 55, 56, 57, 58, 59, 60, 61, 63, 66, 67, 69] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 16, [1, 8, 2, 9, 7], ⟨78, true, (84741/500000)⟩⟩, ⟨.polynomial 31, [21, 0, 4], ⟨48, true, (77493/200000)⟩⟩]
def state61 : List Endpoint := [⟨48, true, (77493/200000)⟩, ⟨78, true, (84741/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-77493/200000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-358331/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-44287/125000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-179751/500000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-169833/500000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-107311/1000000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (77493/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((77493/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (358331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((358331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (44287/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((44287/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (179751/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((179751/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (169833/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((169833/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨678, true, (107311/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((107311/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.projected_budgets.2.t6
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.lower_support_cost
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((16107/125000),(5003/12500)), ((15251/100000),(460261/1000000)), ((624181/1000000),(874241/1000000)), ((51621/100000),(868343/1000000)), ((574489/1000000),(874241/1000000)), ((61997/100000),(868343/1000000)), ((15223/100000),(371751/1000000)), ((48333/125000),(610931/1000000)), ((18819/40000),(195313/250000)), ((38091/125000),(61073/125000)), ((411283/500000),1), ((128853/1000000),(44213/125000)), ((167883/1000000),(467609/1000000)), ((845411/1000000),1)]

def box0 : Box := [((128311/1000000),(402977/1000000)), ((37657/250000),(115107/250000)), ((156017/250000),(874361/1000000)), ((51577/100000),(868501/1000000)), ((286807/500000),(874361/1000000)), ((123977/200000),(868501/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(3827/6250)), ((434647/1000000),(390691/500000)), ((303399/1000000),(61073/125000)), ((16443/20000),1), ((257/2000),(234581/500000)), ((167167/1000000),(233957/500000)), ((84497/100000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(37657/250000)⟩, ⟨1,3,true,(51577/100000)⟩, ⟨2,10,true,(16443/20000)⟩, ⟨2,13,true,(84497/100000)⟩, ⟨3,4,true,(286807/500000)⟩, ⟨3,12,false,(233957/500000)⟩, ⟨4,11,true,(257/2000)⟩, ⟨5,1,false,(115107/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((128311/1000000),(25131/62500)), ((37657/250000),(115107/250000)), ((156017/250000),(34973/40000)), ((51577/100000),(868501/1000000)), ((286807/500000),(874361/1000000)), ((123977/200000),(868387/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(12237/20000)), ((434647/1000000),(390691/500000)), ((152009/500000),(61073/125000)), ((16443/20000),1), ((257/2000),(354263/1000000)), ((167747/1000000),(233957/500000)), ((84497/100000),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(167747/1000000)⟩, ⟨7,2,false,(34973/40000)⟩, ⟨8,5,false,(868387/1000000)⟩, ⟨9,11,false,(468331/1000000)⟩, ⟨10,7,false,(12237/20000)⟩, ⟨11,9,true,(152009/500000)⟩, ⟨11,11,false,(354263/1000000)⟩, ⟨12,0,false,(25131/62500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((64253/500000),(25131/62500)), ((37657/250000),(115107/250000)), ((156017/250000),(34973/40000)), ((51577/100000),(868387/1000000)), ((286807/500000),(34973/40000)), ((123977/200000),(868387/1000000)), ((151593/1000000),(372009/1000000)), ((385409/1000000),(12237/20000)), ((235137/500000),(781343/1000000)), ((152009/500000),(61073/125000)), ((16443/20000),1), ((257/2000),(354263/1000000)), ((167747/1000000),(233957/500000)), ((84497/100000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(385409/1000000)⟩, ⟨13,6,true,(151593/1000000)⟩, ⟨14,6,false,(372009/1000000)⟩, ⟨15,8,false,(781343/1000000)⟩, ⟨16,8,true,(235137/500000)⟩, ⟨17,3,false,(868387/1000000)⟩, ⟨18,4,false,(34973/40000)⟩, ⟨19,0,true,(64253/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64253/500000),(25131/62500)), ((151953/1000000),(115107/250000)), ((624157/1000000),(437153/500000)), ((103193/200000),(868377/1000000)), ((286807/500000),(437153/500000)), ((154981/250000),(868377/1000000)), ((151593/1000000),(372009/1000000)), ((385409/1000000),(12237/20000)), ((235137/500000),(781343/1000000)), ((152009/500000),(61073/125000)), ((16443/20000),1), ((257/2000),(354263/1000000)), ((167747/1000000),(233957/500000)), ((84497/100000),1)]
def cutGroup3 : List Cut := [⟨20,2,false,(437153/500000)⟩, ⟨21,4,false,(437153/500000)⟩, ⟨22,3,false,(868377/1000000)⟩, ⟨23,5,false,(868377/1000000)⟩, ⟨24,2,true,(624157/1000000)⟩, ⟨24,5,true,(154981/250000)⟩, ⟨0,1,true,(151953/1000000)⟩, ⟨1,3,true,(103193/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64253/500000),(25131/62500)), ((151953/1000000),(460313/1000000)), ((624157/1000000),(437131/500000)), ((103193/200000),(868377/1000000)), ((114857/200000),(437153/500000)), ((154981/250000),(868377/1000000)), ((151593/1000000),(372009/1000000)), ((385409/1000000),(12237/20000)), ((235137/500000),(781343/1000000)), ((152009/500000),(61073/125000)), ((411167/500000),1), ((25749/200000),(354263/1000000)), ((41959/250000),(58471/125000)), ((169033/200000),1)]
def cutGroup4 : List Cut := [⟨2,10,true,(411167/500000)⟩, ⟨2,13,true,(169033/200000)⟩, ⟨3,4,true,(114857/200000)⟩, ⟨3,12,false,(58471/125000)⟩, ⟨4,11,true,(25749/200000)⟩, ⟨5,1,false,(460313/1000000)⟩, ⟨6,12,true,(41959/250000)⟩, ⟨7,2,false,(437131/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64253/500000),(200613/500000)), ((151953/1000000),(460313/1000000)), ((624157/1000000),(437131/500000)), ((103193/200000),(868377/1000000)), ((114857/200000),(437153/500000)), ((154981/250000),(21709/25000)), ((7603/50000),(11621/31250)), ((385981/1000000),(122283/200000)), ((235137/500000),(781343/1000000)), ((304419/1000000),(61073/125000)), ((411167/500000),1), ((25749/200000),(177003/500000)), ((41959/250000),(58471/125000)), ((169033/200000),1)]
def cutGroup5 : List Cut := [⟨8,5,false,(21709/25000)⟩, ⟨10,7,false,(122283/200000)⟩, ⟨11,9,true,(304419/1000000)⟩, ⟨11,11,false,(177003/500000)⟩, ⟨12,0,false,(200613/500000)⟩, ⟨12,7,true,(385981/1000000)⟩, ⟨13,6,true,(7603/50000)⟩, ⟨14,6,false,(11621/31250)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128753/1000000),(200613/500000)), ((15251/100000),(460313/1000000)), ((624169/1000000),(437131/500000)), ((103193/200000),(21709/25000)), ((114857/200000),(437131/500000)), ((154989/250000),(21709/25000)), ((7603/50000),(11621/31250)), ((385981/1000000),(122283/200000)), ((235199/500000),(195321/250000)), ((304419/1000000),(61073/125000)), ((411167/500000),1), ((25749/200000),(177003/500000)), ((41959/250000),(58471/125000)), ((169033/200000),1)]
def cutGroup6 : List Cut := [⟨15,8,false,(195321/250000)⟩, ⟨16,8,true,(235199/500000)⟩, ⟨17,3,false,(21709/25000)⟩, ⟨18,4,false,(437131/500000)⟩, ⟨19,0,true,(128753/1000000)⟩, ⟨24,2,true,(624169/1000000)⟩, ⟨24,5,true,(154989/250000)⟩, ⟨0,1,true,(15251/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128753/1000000),(200613/500000)), ((15251/100000),(460261/1000000)), ((624169/1000000),(437131/500000)), ((51621/100000),(21709/25000)), ((574489/1000000),(437131/500000)), ((154989/250000),(21709/25000)), ((7603/50000),(11621/31250)), ((385981/1000000),(122283/200000)), ((235199/500000),(195321/250000)), ((304419/1000000),(61073/125000)), ((411283/500000),1), ((128853/1000000),(177003/500000)), ((167883/1000000),(467609/1000000)), ((845411/1000000),1)]
def cutGroup7 : List Cut := [⟨1,3,true,(51621/100000)⟩, ⟨2,10,true,(411283/500000)⟩, ⟨2,13,true,(845411/1000000)⟩, ⟨3,4,true,(574489/1000000)⟩, ⟨3,12,false,(467609/1000000)⟩, ⟨4,11,true,(128853/1000000)⟩, ⟨5,1,false,(460261/1000000)⟩, ⟨6,12,true,(167883/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128753/1000000),(5003/12500)), ((15251/100000),(460261/1000000)), ((624169/1000000),(874241/1000000)), ((51621/100000),(21709/25000)), ((574489/1000000),(437131/500000)), ((154989/250000),(868343/1000000)), ((15223/100000),(11621/31250)), ((48333/125000),(610931/1000000)), ((235199/500000),(195321/250000)), ((38091/125000),(61073/125000)), ((411283/500000),1), ((128853/1000000),(44213/125000)), ((167883/1000000),(467609/1000000)), ((845411/1000000),1)]
def cutGroup8 : List Cut := [⟨7,2,false,(874241/1000000)⟩, ⟨8,5,false,(868343/1000000)⟩, ⟨10,7,false,(610931/1000000)⟩, ⟨11,9,true,(38091/125000)⟩, ⟨11,11,false,(44213/125000)⟩, ⟨12,0,false,(5003/12500)⟩, ⟨12,7,true,(48333/125000)⟩, ⟨13,6,true,(15223/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨14,6,false,(371751/1000000)⟩, ⟨15,8,false,(195313/250000)⟩, ⟨16,8,true,(18819/40000)⟩, ⟨17,3,false,(868343/1000000)⟩, ⟨18,4,false,(874241/1000000)⟩, ⟨19,0,true,(16107/125000)⟩, ⟨24,2,true,(624181/1000000)⟩, ⟨24,5,true,(61997/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state61, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  exact coordinate_bounds p hbox hs hstate61


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-13100300951/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-11920313369/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-168131376729/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-137317485697/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((7009613993/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-36646696897/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-3029901591/20000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((45509339/2500000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2522456361/500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-55517904187/250000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((16339873677/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-29400692613/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-43359947057/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-227547828761/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((53250420129/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-928352937/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨138, false, (547115114341/1000000000000)⟩, ⟨359, false, (353179/500000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨17, false, (144431424431/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨35, false, (874241/1000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (3029901591/20000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (41412432063/100000000000)⟩, ⟨249, true, (442863357433/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (345060771871/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (609680729253/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((609680729253/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (809384617197/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((809384617197/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (73949/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((73949/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (33575839237/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((33575839237/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (547115114341/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((547115114341/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (353179/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((353179/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (386021087107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((386021087107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (868343/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((868343/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (845509142831/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((845509142831/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (116660396091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((116660396091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (78985540611/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((78985540611/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (793116739913/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((793116739913/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (40986881757/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((40986881757/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (83955430367/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((83955430367/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868343/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868343/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (626710061733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((626710061733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (871145402827/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((871145402827/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (89932585939/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((89932585939/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (144431424431/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((144431424431/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (38458720847/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((38458720847/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (871146622723/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((871146622723/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (646489854367/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((646489854367/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (403056924209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((403056924209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6420656461/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6420656461/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (646489854367/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((646489854367/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874241/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874241/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (809474834823/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((809474834823/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (180938267/390625000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((180938267/390625000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (44168699783/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((44168699783/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (615689554883/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((615689554883/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (63568606501/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-63568606501/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (131657/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-131657/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (145257824911/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-145257824911/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (6615734423/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-6615734423/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (3029901591/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-3029901591/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (41412432063/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-41412432063/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (442863357433/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-442863357433/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (16250065473/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-16250065473/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (345060771871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-345060771871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (472103339/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-472103339/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (9,0,2,3,8) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,0,5,6,8⟩
def clause : Clause := [[(-1,[59, 689]), (-1,[69, 589]), (1,[89, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 3 8 9
def clause : Clause := [[(-1,[238, 169]), (-1,[389, 126]), (-1,[289, 136]), (1,[239, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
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
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 0 2 3 8 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,3) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 60, 55], ⟨147, false, (496343/1000000)⟩⟩, ⟨.polynomial 1, [57, 54, 35], ⟨128, true, (67499/200000)⟩⟩, ⟨.polynomial 2, [86, 75, 83, 82, 25], ⟨25, true, (236717/1000000)⟩⟩, ⟨.polynomial 3, [87, 68, 84, 82, 26], ⟨28, true, (13763/125000)⟩⟩, ⟨.polynomial 4, [84, 71, 82, 79, 23], ⟨36, true, (143481/1000000)⟩⟩, ⟨.polynomial 5, [80, 70, 79, 72, 24], ⟨68, true, (183479/1000000)⟩⟩, ⟨.polynomial 6, [70, 55, 69, 57, 10], ⟨234, true, (137389/1000000)⟩⟩, ⟨.polynomial 7, [84, 67, 83, 68, 36], ⟨147, true, (146971/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (146971/1000000)⟩, ⟨234, true, (137389/1000000)⟩, ⟨68, true, (183479/1000000)⟩, ⟨36, true, (143481/1000000)⟩, ⟨28, true, (13763/125000)⟩, ⟨25, true, (236717/1000000)⟩, ⟨128, true, (67499/200000)⟩, ⟨147, false, (496343/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 54, 64, 59, 23], ⟨146, true, (45381/250000)⟩⟩, ⟨.polynomial 9, [67, 55, 65, 57, 24], ⟨156, true, (5907/40000)⟩⟩, ⟨.polynomial 10, [74, 46, 64, 58, 22], ⟨139, true, (7169/31250)⟩⟩, ⟨.polynomial 11, [87, 66, 82, 71, 10], ⟨27, true, (13069/125000)⟩⟩, ⟨.polynomial 12, [83, 42, 78, 44, 29], ⟨179, true, (72129/500000)⟩⟩, ⟨.polynomial 13, [81, 43, 79, 44, 30], ⟨679, true, (24043/250000)⟩⟩, ⟨.polynomial 14, [10, 57, 79, 77, 22], ⟨38, true, (112667/1000000)⟩⟩, ⟨.polynomial 15, [85, 45, 80, 47, 15], ⟨78, true, (7421/50000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (7421/50000)⟩, ⟨38, true, (112667/1000000)⟩, ⟨679, true, (24043/250000)⟩, ⟨179, true, (72129/500000)⟩, ⟨27, true, (13069/125000)⟩, ⟨139, true, (7169/31250)⟩, ⟨156, true, (5907/40000)⟩, ⟨146, true, (45381/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 91, 62, 13, 72, 96, 37], ⟨236, true, (161117/1000000)⟩⟩, ⟨.polynomial 17, [79, 89, 59, 99, 78, 92, 29], ⟨46, true, (31331/250000)⟩⟩, ⟨.polynomial 18, [80, 89, 60, 6, 76, 94, 32], ⟨57, true, (18731/125000)⟩⟩, ⟨.polynomial 19, [4, 71, 62, 101, 84, 2, 42], ⟨268, true, (1443/8000)⟩⟩, ⟨.polynomial 20, [95, 9, 87, 68, 93, 66, 44], ⟨569, true, (156719/1000000)⟩⟩, ⟨.polynomial 21, [6, 54, 64, 93, 86, 67, 44], ⟨168, true, (61427/500000)⟩⟩, ⟨.polynomial 22, [105, 54, 82, 92, 98, 20, 24], ⟨27, true, (112619/1000000)⟩⟩, ⟨.polynomial 23, [85, 56, 65, 75, 84, 2, 35], ⟨469, true, (179269/1000000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (179269/1000000)⟩, ⟨27, true, (112619/1000000)⟩, ⟨168, true, (61427/500000)⟩, ⟨569, true, (156719/1000000)⟩, ⟨268, true, (1443/8000)⟩, ⟨57, true, (18731/125000)⟩, ⟨46, true, (31331/250000)⟩, ⟨236, true, (161117/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 56, 85, 69, 88, 62, 31], ⟨278, true, (118923/1000000)⟩⟩, ⟨.polynomial 25, [2, 101, 85], ⟨24, true, (298619/1000000)⟩⟩, ⟨.polynomial 26, [21, 98, 72], ⟨13, true, (329481/1000000)⟩⟩, ⟨.polynomial 27, [9, 99, 18], ⟨14, true, (49981/125000)⟩⟩, ⟨.polynomial 28, [10, 95, 4], ⟨49, true, (397593/1000000)⟩⟩, ⟨.polynomial 29, [105, 13, 67], ⟨48, true, (16721/50000)⟩⟩, ⟨.polynomial 30, [105, 102, 20], ⟨15, true, (13347/40000)⟩⟩, ⟨.polynomial 31, [106, 98, 10], ⟨59, true, (342719/1000000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (342719/1000000)⟩, ⟨15, true, (13347/40000)⟩, ⟨48, true, (16721/50000)⟩, ⟨49, true, (397593/1000000)⟩, ⟨14, true, (49981/125000)⟩, ⟨13, true, (329481/1000000)⟩, ⟨24, true, (298619/1000000)⟩, ⟨278, true, (118923/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [104, 26, 10], ⟨18, true, (399333/1000000)⟩⟩, ⟨.polynomial 33, [101, 100, 19], ⟨79, true, (70543/250000)⟩⟩, ⟨.polynomial 34, [17, 90, 80], ⟨123, true, (347117/1000000)⟩⟩, ⟨.polynomial 35, [91, 15, 13], ⟨128, true, (396229/1000000)⟩⟩, ⟨.polynomial 36, [28, 74, 68], ⟨148, true, (332971/1000000)⟩⟩, ⟨.polynomial 37, [69, 24, 67], ⟨189, true, (165129/500000)⟩⟩, ⟨.polynomial 38, [6, 65], ⟨259, true, (9377/50000)⟩⟩, ⟨.polynomial 39, [5, 66], ⟨279, true, (154407/1000000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (154407/1000000)⟩, ⟨259, true, (9377/50000)⟩, ⟨189, true, (165129/500000)⟩, ⟨148, true, (332971/1000000)⟩, ⟨128, true, (396229/1000000)⟩, ⟨123, true, (347117/1000000)⟩, ⟨79, true, (70543/250000)⟩, ⟨18, true, (399333/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [13, 58], ⟨37, true, (14341/100000)⟩⟩, ⟨.polynomial 41, [6, 50], ⟨239, true, (188779/1000000)⟩⟩, ⟨.polynomial 42, [5, 42], ⟨489, true, (134529/1000000)⟩⟩, ⟨.polynomial 43, [12], ⟨13, true, (13347/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [73, 104, 120, 21, 29, 107, 93], ⟨378, true, (9597/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [74, 105, 121, 22, 17, 106], ⟨147, true, (6609/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [75, 106, 122, 23, 17, 105], ⟨479, true, (126951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [76, 107, 123, 24, 15, 8, 86], ⟨579, true, (29/200)⟩⟩]
def state5 : List Endpoint := [⟨579, true, (29/200)⟩, ⟨479, true, (126951/1000000)⟩, ⟨147, true, (6609/40000)⟩, ⟨378, true, (9597/100000)⟩, ⟨13, true, (13347/40000)⟩, ⟨489, true, (134529/1000000)⟩, ⟨239, true, (188779/1000000)⟩, ⟨37, true, (14341/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨579, true, (29/200)⟩, ⟨479, true, (126951/1000000)⟩, ⟨147, true, (6609/40000)⟩, ⟨378, true, (9597/100000)⟩, ⟨13, true, (13347/40000)⟩, ⟨489, true, (134529/1000000)⟩, ⟨239, true, (188779/1000000)⟩, ⟨37, true, (14341/100000)⟩, ⟨279, true, (154407/1000000)⟩, ⟨189, true, (165129/500000)⟩, ⟨128, true, (396229/1000000)⟩, ⟨123, true, (347117/1000000)⟩, ⟨18, true, (399333/1000000)⟩, ⟨59, true, (342719/1000000)⟩, ⟨48, true, (16721/50000)⟩, ⟨24, true, (298619/1000000)⟩, ⟨278, true, (118923/1000000)⟩, ⟨569, true, (156719/1000000)⟩, ⟨57, true, (18731/125000)⟩, ⟨78, true, (7421/50000)⟩, ⟨38, true, (112667/1000000)⟩, ⟨179, true, (72129/500000)⟩, ⟨139, true, (7169/31250)⟩, ⟨156, true, (5907/40000)⟩, ⟨146, true, (45381/250000)⟩, ⟨68, true, (183479/1000000)⟩, ⟨36, true, (143481/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨138, false, (547115114341/1000000000000)⟩, ⟨359, false, (353179/500000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨35, false, (874241/1000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (41412432063/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 18, 22, 23, 27, 29, 32, 33, 35, 37, 38, 39, 42, 43, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 108, 109, 110, 111, 113, 115, 117, 120, 122, 123, 124, 128, 129, 130, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 69, 18, 7, 14, 71, 63], ⟨478, true, (118681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [51, 69, 87, 27, 20, 4, 58], ⟨678, true, (101399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [52, 70, 88, 28, 85, 68, 11], ⟨689, true, (14003/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [50, 26, 89, 91, 92, 67, 5], ⟨467, true, (103389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [49, 21, 88, 92, 55, 36], ⟨356, false, (716739/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [45, 6, 13, 84, 87, 76, 71], ⟨378, true, (113603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [44, 65, 22, 83, 98, 94, 31], ⟨67, true, (103609/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [45, 66, 23, 84, 98, 20, 90], ⟨79, true, (5269/15625)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (5269/15625)⟩, ⟨67, true, (103609/1000000)⟩, ⟨378, true, (113603/1000000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨467, true, (103389/1000000)⟩, ⟨689, true, (14003/40000)⟩, ⟨678, true, (101399/1000000)⟩, ⟨478, true, (118681/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [43, 64, 16, 24, 89, 71, 70], ⟨457, true, (56729/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [42, 10, 76, 81, 102, 24, 100], ⟨27, true, (70087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 11, 77, 82, 21, 90, 85], ⟨127, true, (340191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [44, 12, 78, 83, 79, 35, 69], ⟨167, true, (103663/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [40, 69, 71, 73, 102, 16, 32], ⟨37, true, (3891/20000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [40, 69, 34, 70, 24, 95, 19], ⟨237, true, (36593/250000)⟩⟩, ⟨.polynomial 44, [27, 67], ⟨259, true, (25689/100000)⟩⟩, ⟨.polynomial 45, [98, 45], ⟨39, true, (202549/500000)⟩⟩]
def state7 : List Endpoint := [⟨39, true, (202549/500000)⟩, ⟨259, true, (25689/100000)⟩, ⟨237, true, (36593/250000)⟩, ⟨37, true, (3891/20000)⟩, ⟨167, true, (103663/1000000)⟩, ⟨127, true, (340191/1000000)⟩, ⟨27, true, (70087/500000)⟩, ⟨457, true, (56729/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 46, [99, 69], ⟨289, true, (4449/10000)⟩⟩, ⟨.polynomial 47, [10, 15], ⟨89, true, (355929/500000)⟩⟩, ⟨.polynomial 48, [14, 6], ⟨124, true, (356951/500000)⟩⟩, ⟨.polynomial 49, [9, 108, 98], ⟨24, true, (163087/500000)⟩⟩, ⟨.polynomial 50, [106, 13, 8], ⟨17, true, (18767/62500)⟩⟩, ⟨.polynomial 51, [7, 98, 90], ⟨235, true, (83093/250000)⟩⟩, ⟨.polynomial 52, [101, 99, 13], ⟨245, true, (149729/500000)⟩⟩, ⟨.polynomial 53, [92, 90, 23], ⟨359, true, (331/1000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (331/1000)⟩, ⟨245, true, (149729/500000)⟩, ⟨235, true, (83093/250000)⟩, ⟨17, true, (18767/62500)⟩, ⟨24, true, (163087/500000)⟩, ⟨124, true, (356951/500000)⟩, ⟨89, true, (355929/500000)⟩, ⟨289, true, (4449/10000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 54, [18, 91, 80], ⟨389, true, (299603/1000000)⟩⟩, ⟨.polynomial 2, [118, 38, 116, 115, 74], ⟨25, true, (243927/1000000)⟩⟩, ⟨.polynomial 3, [119, 8, 117, 46, 75], ⟨28, true, (59401/500000)⟩⟩, ⟨.polynomial 4, [117, 111, 11, 115, 72], ⟨36, true, (30511/200000)⟩⟩, ⟨.polynomial 5, [116, 10, 115, 112, 73], ⟨68, true, (93089/500000)⟩⟩, ⟨.polynomial 6, [40, 100, 111, 102, 60], ⟨234, true, (18621/125000)⟩⟩, ⟨.polynomial 55, [41, 5, 112, 52, 61], ⟨239, true, (114539/500000)⟩⟩, ⟨.polynomial 8, [12, 99, 107, 104, 73], ⟨146, true, (184477/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, true, (184477/1000000)⟩, ⟨239, true, (114539/500000)⟩, ⟨234, true, (18621/125000)⟩, ⟨68, true, (93089/500000)⟩, ⟨36, true, (30511/200000)⟩, ⟨28, true, (59401/500000)⟩, ⟨25, true, (243927/1000000)⟩, ⟨389, true, (299603/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨146, true, (184477/1000000)⟩, ⟨239, true, (114539/500000)⟩, ⟨234, true, (18621/125000)⟩, ⟨68, true, (93089/500000)⟩, ⟨36, true, (30511/200000)⟩, ⟨28, true, (59401/500000)⟩, ⟨25, true, (243927/1000000)⟩, ⟨389, true, (299603/1000000)⟩, ⟨359, true, (331/1000)⟩, ⟨245, true, (149729/500000)⟩, ⟨235, true, (83093/250000)⟩, ⟨17, true, (18767/62500)⟩, ⟨24, true, (163087/500000)⟩, ⟨124, true, (356951/500000)⟩, ⟨89, true, (355929/500000)⟩, ⟨289, true, (4449/10000)⟩, ⟨259, true, (25689/100000)⟩, ⟨37, true, (3891/20000)⟩, ⟨127, true, (340191/1000000)⟩, ⟨27, true, (70087/500000)⟩, ⟨457, true, (56729/500000)⟩, ⟨79, true, (5269/15625)⟩, ⟨378, true, (113603/1000000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨689, true, (14003/40000)⟩, ⟨478, true, (118681/1000000)⟩, ⟨489, true, (134529/1000000)⟩, ⟨189, true, (165129/500000)⟩, ⟨128, true, (396229/1000000)⟩, ⟨123, true, (347117/1000000)⟩, ⟨18, true, (399333/1000000)⟩, ⟨59, true, (342719/1000000)⟩, ⟨156, true, (5907/40000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨35, false, (874241/1000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (41412432063/100000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 29, 31, 37, 41, 42, 43, 44, 45, 55, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [29, 64, 76, 72, 43], ⟨139, true, (14821/62500)⟩⟩, ⟨.polynomial 11, [88, 19, 12, 81, 59], ⟨147, true, (84283/500000)⟩⟩, ⟨.polynomial 12, [13, 62, 23, 63, 50], ⟨179, true, (164807/1000000)⟩⟩, ⟨.polynomial 14, [8, 10, 17, 84, 42], ⟨38, true, (30099/250000)⟩⟩, ⟨.polynomial 56, [0, 31, 34, 11, 51], ⟨138, true, (182981/1000000)⟩⟩, ⟨.polynomial 15, [35, 65, 19, 66, 38], ⟨78, true, (169499/1000000)⟩⟩, ⟨.polynomial 57, [37, 32, 20, 72, 58], ⟨589, true, (3483/25000)⟩⟩, ⟨.polynomial 16, [36, 93, 77, 13, 84, 95, 58], ⟨236, true, (171953/1000000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (171953/1000000)⟩, ⟨589, true, (3483/25000)⟩, ⟨78, true, (169499/1000000)⟩, ⟨138, true, (182981/1000000)⟩, ⟨38, true, (30099/250000)⟩, ⟨179, true, (164807/1000000)⟩, ⟨147, true, (84283/500000)⟩, ⟨139, true, (14821/62500)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 17, [17, 92, 76, 98, 21, 94, 51], ⟨46, true, (129903/1000000)⟩⟩, ⟨.polynomial 18, [18, 20, 77, 28, 88, 96, 54], ⟨57, true, (84579/500000)⟩⟩, ⟨.polynomial 20, [96, 9, 92, 82, 41, 80, 64], ⟨569, true, (166997/1000000)⟩⟩, ⟨.polynomial 58, [4, 98, 25, 31, 42, 36, 61], ⟨479, true, (6171/40000)⟩⟩, ⟨.polynomial 59, [41, 37, 7, 92, 93, 10, 53], ⟨347, true, (23387/250000)⟩⟩, ⟨.polynomial 21, [9, 75, 20, 97, 27, 83, 66], ⟨168, true, (128081/1000000)⟩⟩, ⟨.polynomial 22, [26, 75, 94, 44, 101, 42, 49], ⟨27, true, (8817/62500)⟩⟩, ⟨.polynomial 60, [44, 39, 10, 90, 96, 77, 56], ⟨369, true, (186341/1000000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (186341/1000000)⟩, ⟨27, true, (8817/62500)⟩, ⟨168, true, (128081/1000000)⟩, ⟨347, true, (23387/250000)⟩, ⟨479, true, (6171/40000)⟩, ⟨569, true, (166997/1000000)⟩, ⟨57, true, (84579/500000)⟩, ⟨46, true, (129903/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 24, [18, 77, 29, 38, 45, 41, 54], ⟨278, true, (78397/500000)⟩⟩, ⟨.polynomial 25, [2, 104, 97], ⟨24, true, (10221/31250)⟩⟩, ⟨.polynomial 26, [22, 102, 88], ⟨13, true, (67711/200000)⟩⟩, ⟨.polynomial 61, [23, 101, 3], ⟨39, true, (53987/125000)⟩⟩, ⟨.polynomial 27, [11, 104, 20], ⟨14, true, (20369/50000)⟩⟩, ⟨.polynomial 29, [108, 15, 46], ⟨48, true, (19059/50000)⟩⟩, ⟨.polynomial 31, [108, 104, 11], ⟨59, true, (352997/1000000)⟩⟩, ⟨.polynomial 32, [107, 26, 9], ⟨18, true, (407259/1000000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (407259/1000000)⟩, ⟨59, true, (352997/1000000)⟩, ⟨48, true, (19059/50000)⟩, ⟨14, true, (20369/50000)⟩, ⟨39, true, (53987/125000)⟩, ⟨13, true, (67711/200000)⟩, ⟨24, true, (10221/31250)⟩, ⟨278, true, (78397/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [16, 101, 94], ⟨123, true, (357953/1000000)⟩⟩, ⟨.polynomial 62, [103, 8, 88], ⟨258, true, (171397/500000)⟩⟩, ⟨.polynomial 37, [87, 23, 86], ⟨189, true, (350807/1000000)⟩⟩, ⟨.polynomial 63, [5, 86], ⟨248, true, (151767/1000000)⟩⟩, ⟨.polynomial 64, [46, 68], ⟨279, true, (46253/250000)⟩⟩, ⟨.polynomial 65, [37, 65], ⟨589, true, (7859/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [89, 110, 117, 15, 9, 43], ⟨147, true, (169369/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [90, 111, 118, 16, 8, 47, 97], ⟨579, true, (39257/250000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (39257/250000)⟩, ⟨147, true, (169369/1000000)⟩, ⟨589, true, (7859/50000)⟩, ⟨279, true, (46253/250000)⟩, ⟨248, true, (151767/1000000)⟩, ⟨189, true, (350807/1000000)⟩, ⟨258, true, (171397/500000)⟩, ⟨123, true, (357953/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 107, 114, 122, 120, 42, 40], ⟨356, true, (193073/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [88, 104, 23, 50, 11, 106, 100], ⟨478, true, (15457/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 104, 118, 38, 28, 56, 95], ⟨678, true, (13371/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 105, 119, 39, 49, 42, 8], ⟨689, true, (37099/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [87, 68, 120, 122, 18, 45, 49], ⟨246, true, (73077/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [88, 69, 121, 123, 124, 57, 6], ⟨467, true, (6683/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [87, 27, 120, 124, 126, 18], ⟨36, true, (31321/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [88, 28, 121, 125, 44, 13, 54], ⟨268, true, (10097/50000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (10097/50000)⟩, ⟨36, true, (31321/200000)⟩, ⟨467, true, (6683/62500)⟩, ⟨246, true, (73077/200000)⟩, ⟨689, true, (37099/100000)⟩, ⟨678, true, (13371/125000)⟩, ⟨478, true, (15457/125000)⟩, ⟨356, true, (193073/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨268, true, (10097/50000)⟩, ⟨36, true, (31321/200000)⟩, ⟨467, true, (6683/62500)⟩, ⟨246, true, (73077/200000)⟩, ⟨689, true, (37099/100000)⟩, ⟨678, true, (13371/125000)⟩, ⟨478, true, (15457/125000)⟩, ⟨356, true, (193073/500000)⟩, ⟨579, true, (39257/250000)⟩, ⟨589, true, (7859/50000)⟩, ⟨279, true, (46253/250000)⟩, ⟨248, true, (151767/1000000)⟩, ⟨189, true, (350807/1000000)⟩, ⟨123, true, (357953/1000000)⟩, ⟨18, true, (407259/1000000)⟩, ⟨59, true, (352997/1000000)⟩, ⟨14, true, (20369/50000)⟩, ⟨39, true, (53987/125000)⟩, ⟨13, true, (67711/200000)⟩, ⟨24, true, (10221/31250)⟩, ⟨278, true, (78397/500000)⟩, ⟨369, true, (186341/1000000)⟩, ⟨168, true, (128081/1000000)⟩, ⟨347, true, (23387/250000)⟩, ⟨479, true, (6171/40000)⟩, ⟨138, true, (182981/1000000)⟩, ⟨38, true, (30099/250000)⟩, ⟨179, true, (164807/1000000)⟩, ⟨146, true, (184477/1000000)⟩, ⟨239, true, (114539/500000)⟩, ⟨68, true, (93089/500000)⟩, ⟨389, true, (299603/1000000)⟩, ⟨245, true, (149729/500000)⟩, ⟨124, true, (356951/500000)⟩, ⟨89, true, (355929/500000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 35, 36, 37, 40, 41, 43, 47, 49, 53, 54, 63, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [50, 4, 83, 30, 15, 9], ⟨569, true, (41777/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [48, 25, 11, 82, 83, 76, 32], ⟨378, true, (57943/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [47, 67, 22, 82, 93, 89, 32], ⟨67, true, (4157/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [48, 68, 23, 83, 93, 18, 37], ⟨79, true, (68877/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [47, 68, 81, 83, 86, 29, 35], ⟨368, true, (38027/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [47, 67, 15, 25, 37, 74, 73], ⟨457, true, (28927/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [46, 30, 77, 29, 98, 25, 96], ⟨27, true, (143733/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 31, 78, 30, 20, 40, 85], ⟨127, true, (69433/200000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (69433/200000)⟩, ⟨27, true, (143733/1000000)⟩, ⟨457, true, (28927/250000)⟩, ⟨368, true, (38027/250000)⟩, ⟨79, true, (68877/200000)⟩, ⟨67, true, (4157/40000)⟩, ⟨378, true, (57943/500000)⟩, ⟨569, true, (41777/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [48, 32, 79, 31, 80, 36, 72], ⟨167, true, (104019/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 72, 74, 76, 16, 81, 4], ⟨367, true, (36313/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [46, 72, 37, 73, 28, 36, 27], ⟨37, true, (201189/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [47, 73, 38, 74, 24, 93, 40], ⟨237, true, (38543/250000)⟩⟩, ⟨.polynomial 44, [27, 71], ⟨259, true, (132297/500000)⟩⟩, ⟨.polynomial 46, [47, 72], ⟨289, true, (114087/250000)⟩⟩, ⟨.polynomial 47, [11, 19], ⟨89, true, (717743/1000000)⟩⟩, ⟨.polynomial 48, [17, 6], ⟨124, true, (717797/1000000)⟩⟩]
def state16 : List Endpoint := [⟨124, true, (717797/1000000)⟩, ⟨89, true, (717743/1000000)⟩, ⟨289, true, (114087/250000)⟩, ⟨259, true, (132297/500000)⟩, ⟨237, true, (38543/250000)⟩, ⟨37, true, (201189/1000000)⟩, ⟨367, true, (36313/250000)⟩, ⟨167, true, (104019/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [9, 104, 97], ⟨24, true, (329733/1000000)⟩⟩, ⟨.polynomial 66, [18, 100, 38], ⟨39, true, (217973/500000)⟩⟩, ⟨.polynomial 67, [105, 101, 17], ⟨59, true, (88277/250000)⟩⟩, ⟨.polynomial 50, [104, 16, 10], ⟨17, true, (18809/62500)⟩⟩, ⟨.polynomial 51, [8, 100, 93], ⟨235, true, (85043/250000)⟩⟩, ⟨.polynomial 52, [102, 101, 15], ⟨245, true, (75427/250000)⟩⟩, ⟨.polynomial 1, [101, 22, 44], ⟨128, true, (423021/1000000)⟩⟩, ⟨.polynomial 53, [96, 94, 31], ⟨359, true, (85757/250000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (85757/250000)⟩, ⟨128, true, (423021/1000000)⟩, ⟨245, true, (75427/250000)⟩, ⟨235, true, (85043/250000)⟩, ⟨17, true, (18809/62500)⟩, ⟨59, true, (88277/250000)⟩, ⟨39, true, (217973/500000)⟩, ⟨24, true, (329733/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [22, 95, 86], ⟨389, true, (150943/500000)⟩⟩, ⟨.polynomial 68, [27, 31, 30], ⟨468, true, (21097/62500)⟩⟩, ⟨.polynomial 2, [118, 7, 116, 115, 82], ⟨25, true, (245103/1000000)⟩⟩, ⟨.polynomial 3, [119, 12, 117, 53, 83], ⟨28, true, (30523/250000)⟩⟩, ⟨.polynomial 4, [117, 111, 10, 115, 80], ⟨36, true, (157217/1000000)⟩⟩, ⟨.polynomial 5, [116, 14, 115, 112, 81], ⟨68, true, (187067/1000000)⟩⟩, ⟨.polynomial 69, [43, 41, 112, 14, 74], ⟨234, true, (76647/500000)⟩⟩, ⟨.polynomial 70, [44, 17, 113, 109, 75], ⟨239, true, (239661/1000000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (239661/1000000)⟩, ⟨234, true, (76647/500000)⟩, ⟨68, true, (187067/1000000)⟩, ⟨36, true, (157217/1000000)⟩, ⟨28, true, (30523/250000)⟩, ⟨25, true, (245103/1000000)⟩, ⟨468, true, (21097/62500)⟩, ⟨389, true, (150943/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨239, true, (239661/1000000)⟩, ⟨234, true, (76647/500000)⟩, ⟨68, true, (187067/1000000)⟩, ⟨36, true, (157217/1000000)⟩, ⟨28, true, (30523/250000)⟩, ⟨25, true, (245103/1000000)⟩, ⟨468, true, (21097/62500)⟩, ⟨389, true, (150943/500000)⟩, ⟨359, true, (85757/250000)⟩, ⟨128, true, (423021/1000000)⟩, ⟨245, true, (75427/250000)⟩, ⟨235, true, (85043/250000)⟩, ⟨17, true, (18809/62500)⟩, ⟨59, true, (88277/250000)⟩, ⟨24, true, (329733/1000000)⟩, ⟨124, true, (717797/1000000)⟩, ⟨89, true, (717743/1000000)⟩, ⟨289, true, (114087/250000)⟩, ⟨259, true, (132297/500000)⟩, ⟨37, true, (201189/1000000)⟩, ⟨367, true, (36313/250000)⟩, ⟨127, true, (69433/200000)⟩, ⟨457, true, (28927/250000)⟩, ⟨79, true, (68877/200000)⟩, ⟨378, true, (57943/500000)⟩, ⟨246, true, (73077/200000)⟩, ⟨689, true, (37099/100000)⟩, ⟨478, true, (15457/125000)⟩, ⟨356, true, (193073/500000)⟩, ⟨589, true, (7859/50000)⟩, ⟨189, true, (350807/1000000)⟩, ⟨123, true, (357953/1000000)⟩, ⟨18, true, (407259/1000000)⟩, ⟨14, true, (20369/50000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 24, 26, 28, 30, 35, 36, 38, 39, 41, 44, 45, 46, 48, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 71, [14, 68, 33, 10, 47], ⟨45, true, (95769/500000)⟩⟩, ⟨.polynomial 8, [16, 71, 78, 75, 49], ⟨146, true, (37011/200000)⟩⟩, ⟨.polynomial 10, [33, 66, 78, 74, 47], ⟨139, true, (47673/200000)⟩⟩, ⟨.polynomial 11, [89, 24, 15, 82, 62], ⟨147, true, (170579/1000000)⟩⟩, ⟨.polynomial 12, [16, 65, 27, 66, 54], ⟨179, true, (83417/500000)⟩⟩, ⟨.polynomial 14, [9, 12, 21, 85, 46], ⟨38, true, (122539/1000000)⟩⟩, ⟨.polynomial 56, [0, 36, 38, 13, 55], ⟨138, true, (190477/1000000)⟩⟩, ⟨.polynomial 15, [39, 68, 23, 69, 42], ⟨78, true, (85803/500000)⟩⟩]
def state19 : List Endpoint := [⟨78, true, (85803/500000)⟩, ⟨138, true, (190477/1000000)⟩, ⟨38, true, (122539/1000000)⟩, ⟨179, true, (83417/500000)⟩, ⟨147, true, (170579/1000000)⟩, ⟨139, true, (47673/200000)⟩, ⟨146, true, (37011/200000)⟩, ⟨45, true, (95769/500000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 16, [39, 93, 78, 13, 85, 95, 61], ⟨236, true, (173681/1000000)⟩⟩, ⟨.polynomial 17, [19, 92, 77, 98, 24, 94, 54], ⟨46, true, (653/5000)⟩⟩, ⟨.polynomial 72, [82, 91, 80, 23, 38, 92, 65], ⟨156, true, (149403/1000000)⟩⟩, ⟨.polynomial 73, [10, 86, 77, 100, 24, 36, 65], ⟨256, true, (96439/500000)⟩⟩, ⟨.polynomial 20, [97, 9, 93, 84, 25, 82, 68], ⟨569, true, (168669/1000000)⟩⟩, ⟨.polynomial 58, [42, 99, 29, 35, 26, 40, 65], ⟨479, true, (81117/500000)⟩⟩, ⟨.polynomial 59, [45, 41, 7, 93, 94, 10, 57], ⟨347, true, (98551/1000000)⟩⟩, ⟨.polynomial 21, [9, 78, 22, 98, 31, 85, 70], ⟨168, true, (129247/1000000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (129247/1000000)⟩, ⟨347, true, (98551/1000000)⟩, ⟨479, true, (81117/500000)⟩, ⟨569, true, (168669/1000000)⟩, ⟨256, true, (96439/500000)⟩, ⟨156, true, (149403/1000000)⟩, ⟨46, true, (653/5000)⟩, ⟨236, true, (173681/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [30, 78, 95, 48, 102, 25, 53], ⟨27, true, (29177/200000)⟩⟩, ⟨.polynomial 60, [48, 43, 10, 92, 97, 80, 60], ⟨369, true, (40301/200000)⟩⟩, ⟨.polynomial 74, [17, 79, 84, 10, 31, 45, 72], ⟨578, true, (96061/1000000)⟩⟩, ⟨.polynomial 24, [20, 81, 34, 43, 50, 46, 59], ⟨278, true, (81593/500000)⟩⟩, ⟨.polynomial 25, [3, 106, 99], ⟨24, true, (66377/200000)⟩⟩, ⟨.polynomial 26, [24, 104, 91], ⟨13, true, (343217/1000000)⟩⟩, ⟨.polynomial 61, [25, 103, 4], ⟨39, true, (225861/500000)⟩⟩, ⟨.polynomial 27, [13, 106, 21], ⟨14, true, (81731/200000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (81731/200000)⟩, ⟨39, true, (225861/500000)⟩, ⟨13, true, (343217/1000000)⟩, ⟨24, true, (66377/200000)⟩, ⟨278, true, (81593/500000)⟩, ⟨578, true, (96061/1000000)⟩, ⟨369, true, (40301/200000)⟩, ⟨27, true, (29177/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 29, [110, 16, 51], ⟨48, true, (194131/500000)⟩⟩, ⟨.polynomial 31, [110, 106, 12], ⟨59, true, (354669/1000000)⟩⟩, ⟨.polynomial 32, [109, 28, 10], ⟨18, true, (204657/500000)⟩⟩, ⟨.polynomial 34, [18, 104, 97], ⟨123, true, (359681/1000000)⟩⟩, ⟨.polynomial 75, [16, 105, 17], ⟨125, true, (435281/1000000)⟩⟩, ⟨.polynomial 62, [107, 9, 10], ⟨258, true, (352247/1000000)⟩⟩, ⟨.polynomial 37, [92, 25, 91], ⟨189, true, (176417/500000)⟩⟩, ⟨.polynomial 63, [6, 91], ⟨248, true, (154587/1000000)⟩⟩]
def state22 : List Endpoint := [⟨248, true, (154587/1000000)⟩, ⟨189, true, (176417/500000)⟩, ⟨258, true, (352247/1000000)⟩, ⟨125, true, (435281/1000000)⟩, ⟨123, true, (359681/1000000)⟩, ⟨18, true, (204657/500000)⟩, ⟨59, true, (354669/1000000)⟩, ⟨48, true, (194131/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 64, [53, 74], ⟨279, true, (37761/200000)⟩⟩, ⟨.polynomial 65, [41, 71], ⟨589, true, (162891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [94, 113, 120, 17, 8, 52, 100], ⟨579, true, (39611/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [93, 110, 116, 124, 122, 46, 43], ⟨356, true, (196887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [94, 111, 117, 125, 35, 46, 102], ⟨456, true, (154687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [94, 22, 123, 56, 122, 1, 0], ⟨567, true, (142887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [94, 108, 121, 41, 30, 62, 100], ⟨678, true, (269/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [95, 109, 122, 42, 55, 46, 8], ⟨689, true, (187049/500000)⟩⟩]
def state23 : List Endpoint := [⟨689, true, (187049/500000)⟩, ⟨678, true, (269/2500)⟩, ⟨567, true, (142887/1000000)⟩, ⟨456, true, (154687/1000000)⟩, ⟨356, true, (196887/500000)⟩, ⟨579, true, (39611/250000)⟩, ⟨589, true, (162891/1000000)⟩, ⟨279, true, (37761/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [93, 29, 123, 125, 19, 50, 55], ⟨246, true, (368537/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [94, 30, 124, 126, 127, 63, 37], ⟨467, true, (53713/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [93, 29, 123, 127, 129, 19], ⟨36, true, (159601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [94, 30, 124, 128, 47, 13, 60], ⟨268, true, (103697/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [93, 4, 125, 46, 18, 10], ⟨569, true, (33939/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [93, 115, 122, 36, 16, 117], ⟨156, true, (75407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [92, 32, 13, 125, 126, 119, 53], ⟨378, true, (58069/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [91, 28, 27, 125, 136, 132, 49], ⟨67, true, (10403/100000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (10403/100000)⟩, ⟨378, true, (58069/500000)⟩, ⟨156, true, (75407/500000)⟩, ⟨569, true, (33939/200000)⟩, ⟨268, true, (103697/500000)⟩, ⟨36, true, (159601/1000000)⟩, ⟨467, true, (53713/500000)⟩, ⟨246, true, (368537/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨67, true, (10403/100000)⟩, ⟨378, true, (58069/500000)⟩, ⟨156, true, (75407/500000)⟩, ⟨569, true, (33939/200000)⟩, ⟨268, true, (103697/500000)⟩, ⟨36, true, (159601/1000000)⟩, ⟨467, true, (53713/500000)⟩, ⟨246, true, (368537/1000000)⟩, ⟨689, true, (187049/500000)⟩, ⟨678, true, (269/2500)⟩, ⟨567, true, (142887/1000000)⟩, ⟨356, true, (196887/500000)⟩, ⟨579, true, (39611/250000)⟩, ⟨589, true, (162891/1000000)⟩, ⟨279, true, (37761/200000)⟩, ⟨248, true, (154587/1000000)⟩, ⟨189, true, (176417/500000)⟩, ⟨123, true, (359681/1000000)⟩, ⟨18, true, (204657/500000)⟩, ⟨59, true, (354669/1000000)⟩, ⟨14, true, (81731/200000)⟩, ⟨39, true, (225861/500000)⟩, ⟨13, true, (343217/1000000)⟩, ⟨24, true, (66377/200000)⟩, ⟨278, true, (81593/500000)⟩, ⟨578, true, (96061/1000000)⟩, ⟨369, true, (40301/200000)⟩, ⟨168, true, (129247/1000000)⟩, ⟨347, true, (98551/1000000)⟩, ⟨479, true, (81117/500000)⟩, ⟨256, true, (96439/500000)⟩, ⟨138, true, (190477/1000000)⟩, ⟨38, true, (122539/1000000)⟩, ⟨179, true, (83417/500000)⟩, ⟨146, true, (37011/200000)⟩, ⟨239, true, (239661/1000000)⟩, ⟨468, true, (21097/62500)⟩, ⟨389, true, (150943/500000)⟩, ⟨245, true, (75427/250000)⟩, ⟨124, true, (717797/1000000)⟩, ⟨89, true, (717743/1000000)⟩, ⟨367, true, (36313/250000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 41, 42, 43, 46, 48, 54, 55, 58, 63, 64, 68, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137, 138] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [52, 25, 24, 86, 95, 19, 40], ⟨79, true, (69203/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [51, 72, 84, 86, 89, 32, 38], ⟨368, true, (154057/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 71, 16, 26, 40, 77, 76], ⟨457, true, (28989/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 32, 80, 31, 20, 42, 87], ⟨127, true, (348811/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 33, 81, 32, 82, 38, 75], ⟨167, true, (13011/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [47, 15, 46, 84, 86, 80, 41], ⟨478, true, (124731/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [50, 76, 31, 79, 17, 84, 4], ⟨367, true, (146741/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [50, 76, 40, 77, 29, 39, 28], ⟨37, true, (103207/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (103207/500000)⟩, ⟨367, true, (146741/1000000)⟩, ⟨478, true, (124731/1000000)⟩, ⟨167, true, (13011/125000)⟩, ⟨127, true, (348811/1000000)⟩, ⟨457, true, (28989/250000)⟩, ⟨368, true, (154057/1000000)⟩, ⟨79, true, (69203/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [51, 77, 41, 78, 25, 96, 43], ⟨237, true, (3121/20000)⟩⟩, ⟨.polynomial 44, [28, 75], ⟨259, true, (265847/1000000)⟩⟩, ⟨.polynomial 46, [50, 76], ⟨289, true, (460121/1000000)⟩⟩, ⟨.polynomial 76, [50, 61], ⟨249, true, (229121/500000)⟩⟩, ⟨.polynomial 47, [12, 21], ⟨89, true, (8981/12500)⟩⟩, ⟨.polynomial 48, [19, 8], ⟨124, true, (179591/250000)⟩⟩, ⟨.polynomial 66, [19, 103, 40], ⟨39, true, (227053/500000)⟩⟩, ⟨.polynomial 67, [107, 104, 18], ⟨59, true, (71139/200000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (71139/200000)⟩, ⟨39, true, (227053/500000)⟩, ⟨124, true, (179591/250000)⟩, ⟨89, true, (8981/12500)⟩, ⟨249, true, (229121/500000)⟩, ⟨289, true, (460121/1000000)⟩, ⟨259, true, (265847/1000000)⟩, ⟨237, true, (3121/20000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 50, [106, 16, 11], ⟨17, true, (150559/500000)⟩⟩, ⟨.polynomial 51, [8, 103, 96], ⟨235, true, (6841/20000)⟩⟩, ⟨.polynomial 52, [105, 104, 15], ⟨245, true, (75489/250000)⟩⟩, ⟨.polynomial 77, [49, 104, 21], ⟨125, true, (109173/250000)⟩⟩, ⟨.polynomial 1, [105, 24, 47], ⟨128, true, (429641/1000000)⟩⟩, ⟨.polynomial 53, [100, 98, 33], ⟨359, true, (86111/250000)⟩⟩, ⟨.polynomial 54, [23, 99, 91], ⟨389, true, (151069/500000)⟩⟩, ⟨.polynomial 68, [29, 17, 32], ⟨468, true, (339757/1000000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (339757/1000000)⟩, ⟨389, true, (151069/500000)⟩, ⟨359, true, (86111/250000)⟩, ⟨128, true, (429641/1000000)⟩, ⟨125, true, (109173/250000)⟩, ⟨245, true, (75489/250000)⟩, ⟨235, true, (6841/20000)⟩, ⟨17, true, (150559/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨468, true, (339757/1000000)⟩, ⟨389, true, (151069/500000)⟩, ⟨359, true, (86111/250000)⟩, ⟨128, true, (429641/1000000)⟩, ⟨125, true, (109173/250000)⟩, ⟨245, true, (75489/250000)⟩, ⟨235, true, (6841/20000)⟩, ⟨17, true, (150559/500000)⟩, ⟨59, true, (71139/200000)⟩, ⟨39, true, (227053/500000)⟩, ⟨124, true, (179591/250000)⟩, ⟨89, true, (8981/12500)⟩, ⟨249, true, (229121/500000)⟩, ⟨289, true, (460121/1000000)⟩, ⟨259, true, (265847/1000000)⟩, ⟨37, true, (103207/500000)⟩, ⟨367, true, (146741/1000000)⟩, ⟨478, true, (124731/1000000)⟩, ⟨127, true, (348811/1000000)⟩, ⟨457, true, (28989/250000)⟩, ⟨79, true, (69203/200000)⟩, ⟨378, true, (58069/500000)⟩, ⟨246, true, (368537/1000000)⟩, ⟨689, true, (187049/500000)⟩, ⟨589, true, (162891/1000000)⟩, ⟨248, true, (154587/1000000)⟩, ⟨189, true, (176417/500000)⟩, ⟨123, true, (359681/1000000)⟩, ⟨18, true, (204657/500000)⟩, ⟨14, true, (81731/200000)⟩, ⟨24, true, (66377/200000)⟩, ⟨38, true, (122539/1000000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25, 31, 32, 37, 39, 40, 41, 42, 44, 47, 56, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 2, [87, 8, 85, 84, 53], ⟨25, true, (49079/200000)⟩⟩, ⟨.polynomial 3, [88, 12, 86, 32, 54], ⟨28, true, (61451/500000)⟩⟩, ⟨.polynomial 4, [86, 81, 11, 84, 51], ⟨36, true, (79981/500000)⟩⟩, ⟨.polynomial 5, [85, 14, 84, 82, 52], ⟨68, true, (187179/1000000)⟩⟩, ⟨.polynomial 69, [31, 29, 82, 14, 45], ⟨234, true, (154977/1000000)⟩⟩, ⟨.polynomial 70, [32, 18, 83, 79, 46], ⟨239, true, (121189/500000)⟩⟩, ⟨.polynomial 71, [36, 72, 35, 11, 51], ⟨45, true, (24053/125000)⟩⟩, ⟨.polynomial 8, [17, 75, 82, 79, 53], ⟨146, true, (185139/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (185139/1000000)⟩, ⟨45, true, (24053/125000)⟩, ⟨239, true, (121189/500000)⟩, ⟨234, true, (154977/1000000)⟩, ⟨68, true, (187179/1000000)⟩, ⟨36, true, (79981/500000)⟩, ⟨28, true, (61451/500000)⟩, ⟨25, true, (49079/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 9, [12, 76, 83, 78, 54], ⟨156, true, (9439/62500)⟩⟩, ⟨.polynomial 78, [19, 71, 83, 75, 52], ⟨149, true, (31577/250000)⟩⟩, ⟨.polynomial 11, [93, 28, 17, 87, 67], ⟨147, true, (85529/500000)⟩⟩, ⟨.polynomial 12, [18, 70, 31, 71, 59], ⟨179, true, (167301/1000000)⟩⟩, ⟨.polynomial 14, [10, 13, 23, 90, 51], ⟨38, true, (61473/500000)⟩⟩, ⟨.polynomial 15, [41, 72, 24, 73, 46], ⟨78, true, (2688/15625)⟩⟩, ⟨.polynomial 79, [92, 40, 17, 15, 53], ⟨138, true, (192339/1000000)⟩⟩, ⟨.polynomial 80, [23, 38, 94, 39, 62], ⟨569, true, (21267/125000)⟩⟩]
def state29 : List Endpoint := [⟨569, true, (21267/125000)⟩, ⟨138, true, (192339/1000000)⟩, ⟨78, true, (2688/15625)⟩, ⟨38, true, (61473/500000)⟩, ⟨179, true, (167301/1000000)⟩, ⟨147, true, (85529/500000)⟩, ⟨149, true, (31577/250000)⟩, ⟨156, true, (9439/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [43, 98, 84, 15, 91, 100, 67], ⟨236, true, (43493/250000)⟩⟩, ⟨.polynomial 17, [22, 97, 83, 103, 27, 99, 60], ⟨46, true, (32673/250000)⟩⟩, ⟨.polynomial 73, [11, 91, 82, 104, 26, 40, 70], ⟨256, true, (24443/125000)⟩⟩, ⟨.polynomial 58, [43, 102, 30, 38, 27, 36, 69], ⟨479, true, (163953/1000000)⟩⟩, ⟨.polynomial 59, [47, 37, 5, 97, 98, 9, 61], ⟨347, true, (49793/500000)⟩⟩, ⟨.polynomial 21, [8, 82, 22, 101, 32, 89, 74], ⟨168, true, (25881/200000)⟩⟩, ⟨.polynomial 22, [52, 82, 99, 50, 105, 25, 57], ⟨27, true, (147247/1000000)⟩⟩, ⟨.polynomial 60, [50, 46, 8, 96, 101, 84, 64], ⟨369, true, (203951/1000000)⟩⟩]
def state30 : List Endpoint := [⟨369, true, (203951/1000000)⟩, ⟨27, true, (147247/1000000)⟩, ⟨168, true, (25881/200000)⟩, ⟨347, true, (49793/500000)⟩, ⟨479, true, (163953/1000000)⟩, ⟨256, true, (24443/125000)⟩, ⟨46, true, (32673/250000)⟩, ⟨236, true, (43493/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 74, [17, 83, 88, 10, 32, 41, 76], ⟨578, true, (97083/1000000)⟩⟩, ⟨.polynomial 24, [20, 85, 35, 46, 52, 42, 63], ⟨278, true, (82171/500000)⟩⟩, ⟨.polynomial 25, [3, 109, 103], ⟨24, true, (333247/1000000)⟩⟩, ⟨.polynomial 26, [24, 107, 95], ⟨13, true, (172981/500000)⟩⟩, ⟨.polynomial 61, [25, 107, 4], ⟨39, true, (456913/1000000)⟩⟩, ⟨.polynomial 29, [112, 15, 46], ⟨48, true, (389763/1000000)⟩⟩, ⟨.polynomial 31, [112, 109, 14], ⟨59, true, (44517/125000)⟩⟩, ⟨.polynomial 32, [111, 27, 9], ⟨18, true, (25599/62500)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (25599/62500)⟩, ⟨59, true, (44517/125000)⟩, ⟨48, true, (389763/1000000)⟩, ⟨39, true, (456913/1000000)⟩, ⟨13, true, (172981/500000)⟩, ⟨24, true, (333247/1000000)⟩, ⟨278, true, (82171/500000)⟩, ⟨578, true, (97083/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 34, [15, 107, 100], ⟨123, true, (89993/250000)⟩⟩, ⟨.polynomial 75, [14, 108, 24], ⟨125, true, (27473/62500)⟩⟩, ⟨.polynomial 62, [110, 8, 9], ⟨258, true, (14177/40000)⟩⟩, ⟨.polynomial 81, [14, 102, 15], ⟨349, true, (356539/1000000)⟩⟩, ⟨.polynomial 36, [25, 53, 96], ⟨148, true, (388789/1000000)⟩⟩, ⟨.polynomial 37, [97, 25, 96], ⟨189, true, (353301/1000000)⟩⟩, ⟨.polynomial 63, [8, 96], ⟨248, true, (31037/200000)⟩⟩, ⟨.polynomial 64, [57, 79], ⟨279, true, (1897/10000)⟩⟩]
def state32 : List Endpoint := [⟨279, true, (1897/10000)⟩, ⟨248, true, (31037/200000)⟩, ⟨189, true, (353301/1000000)⟩, ⟨148, true, (388789/1000000)⟩, ⟨349, true, (356539/1000000)⟩, ⟨258, true, (14177/40000)⟩, ⟨125, true, (27473/62500)⟩, ⟨123, true, (89993/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [42, 76], ⟨589, true, (40891/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [99, 118, 124, 18, 10, 55, 105], ⟨579, true, (31771/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [98, 115, 121, 128, 126, 48, 44], ⟨356, true, (197591/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [99, 116, 122, 129, 36, 48, 107], ⟨456, true, (30983/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [99, 23, 127, 59, 126, 1, 0], ⟨567, true, (28701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [99, 113, 125, 42, 31, 66, 105], ⟨678, true, (107697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [100, 114, 126, 43, 57, 47, 8], ⟨689, true, (374689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [98, 38, 127, 129, 20, 52, 57], ⟨246, true, (369167/1000000)⟩⟩]
def state33 : List Endpoint := [⟨246, true, (369167/1000000)⟩, ⟨689, true, (374689/1000000)⟩, ⟨678, true, (107697/1000000)⟩, ⟨567, true, (28701/200000)⟩, ⟨456, true, (30983/200000)⟩, ⟨356, true, (197591/500000)⟩, ⟨579, true, (31771/200000)⟩, ⟨589, true, (40891/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [99, 39, 128, 130, 131, 67, 37], ⟨467, true, (107531/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [98, 33, 128, 131, 133, 20], ⟨36, true, (80193/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [99, 34, 129, 132, 48, 15, 63], ⟨268, true, (208859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [98, 4, 130, 47, 20, 10], ⟨569, true, (170639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [98, 120, 127, 35, 64, 16, 42], ⟨469, true, (209729/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [99, 121, 128, 36, 19, 123], ⟨156, true, (3029/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [99, 46, 129, 6, 95, 17], ⟨168, false, (20489/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [99, 35, 15, 132, 133, 126, 56], ⟨378, true, (58083/500000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (58083/500000)⟩, ⟨168, false, (20489/62500)⟩, ⟨156, true, (3029/20000)⟩, ⟨469, true, (209729/1000000)⟩, ⟨569, true, (170639/1000000)⟩, ⟨268, true, (208859/1000000)⟩, ⟨36, true, (80193/500000)⟩, ⟨467, true, (107531/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨378, true, (58083/500000)⟩, ⟨168, false, (20489/62500)⟩, ⟨156, true, (3029/20000)⟩, ⟨469, true, (209729/1000000)⟩, ⟨569, true, (170639/1000000)⟩, ⟨268, true, (208859/1000000)⟩, ⟨36, true, (80193/500000)⟩, ⟨467, true, (107531/1000000)⟩, ⟨246, true, (369167/1000000)⟩, ⟨689, true, (374689/1000000)⟩, ⟨678, true, (107697/1000000)⟩, ⟨567, true, (28701/200000)⟩, ⟨356, true, (197591/500000)⟩, ⟨579, true, (31771/200000)⟩, ⟨589, true, (40891/250000)⟩, ⟨279, true, (1897/10000)⟩, ⟨248, true, (31037/200000)⟩, ⟨189, true, (353301/1000000)⟩, ⟨123, true, (89993/250000)⟩, ⟨18, true, (25599/62500)⟩, ⟨59, true, (44517/125000)⟩, ⟨39, true, (456913/1000000)⟩, ⟨13, true, (172981/500000)⟩, ⟨24, true, (333247/1000000)⟩, ⟨278, true, (82171/500000)⟩, ⟨578, true, (97083/1000000)⟩, ⟨369, true, (203951/1000000)⟩, ⟨168, true, (25881/200000)⟩, ⟨347, true, (49793/500000)⟩, ⟨479, true, (163953/1000000)⟩, ⟨256, true, (24443/125000)⟩, ⟨46, true, (32673/250000)⟩, ⟨138, true, (192339/1000000)⟩, ⟨38, true, (61473/500000)⟩, ⟨179, true, (167301/1000000)⟩, ⟨146, true, (185139/1000000)⟩, ⟨239, true, (121189/500000)⟩, ⟨68, true, (187179/1000000)⟩, ⟨468, true, (339757/1000000)⟩, ⟨389, true, (151069/500000)⟩, ⟨245, true, (75489/250000)⟩, ⟨124, true, (179591/250000)⟩, ⟨89, true, (8981/12500)⟩, ⟨367, true, (146741/1000000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 41, 43, 44, 48, 50, 52, 56, 57, 61, 66, 67, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [54, 25, 24, 88, 98, 94, 37], ⟨67, true, (104043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [55, 26, 25, 89, 98, 21, 43], ⟨79, true, (86629/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [54, 75, 87, 89, 92, 34, 41], ⟨368, true, (77239/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 74, 18, 27, 43, 80, 79], ⟨457, true, (115983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [53, 33, 83, 32, 22, 45, 90], ⟨127, true, (349121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 34, 84, 33, 85, 40, 78], ⟨167, true, (104099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [50, 17, 49, 87, 89, 83, 44], ⟨478, true, (125017/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [53, 79, 32, 82, 19, 87, 4], ⟨367, true, (29407/200000)⟩⟩]
def state35 : List Endpoint := [⟨367, true, (29407/200000)⟩, ⟨478, true, (125017/1000000)⟩, ⟨167, true, (104099/1000000)⟩, ⟨127, true, (349121/1000000)⟩, ⟨457, true, (115983/1000000)⟩, ⟨368, true, (77239/500000)⟩, ⟨79, true, (86629/250000)⟩, ⟨67, true, (104043/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [53, 79, 42, 80, 30, 41, 29], ⟨37, true, (207907/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [54, 80, 43, 81, 27, 99, 45], ⟨237, true, (156509/1000000)⟩⟩, ⟨.polynomial 44, [30, 78], ⟨259, true, (266947/1000000)⟩⟩, ⟨.polynomial 46, [53, 79], ⟨289, true, (460593/1000000)⟩⟩, ⟨.polynomial 76, [53, 64], ⟨249, true, (114651/250000)⟩⟩, ⟨.polynomial 47, [12, 23], ⟨89, true, (71859/100000)⟩⟩, ⟨.polynomial 48, [21, 8], ⟨124, true, (8981/12500)⟩⟩, ⟨.polynomial 66, [21, 106, 41], ⟨39, true, (457337/1000000)⟩⟩]
def state36 : List Endpoint := [⟨39, true, (457337/1000000)⟩, ⟨124, true, (8981/12500)⟩, ⟨89, true, (71859/100000)⟩, ⟨249, true, (114651/250000)⟩, ⟨289, true, (460593/1000000)⟩, ⟨259, true, (266947/1000000)⟩, ⟨237, true, (156509/1000000)⟩, ⟨37, true, (207907/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 82, [47, 107, 19], ⟨49, true, (433421/1000000)⟩⟩, ⟨.polynomial 67, [111, 108, 21], ⟨59, true, (356639/1000000)⟩⟩, ⟨.polynomial 50, [110, 17, 12], ⟨17, true, (150571/500000)⟩⟩, ⟨.polynomial 51, [9, 107, 100], ⟨235, true, (342509/1000000)⟩⟩, ⟨.polynomial 52, [109, 108, 16], ⟨245, true, (301983/1000000)⟩⟩, ⟨.polynomial 77, [51, 108, 23], ⟨125, true, (219997/500000)⟩⟩, ⟨.polynomial 1, [109, 27, 49], ⟨128, true, (13477/31250)⟩⟩, ⟨.polynomial 53, [104, 102, 36], ⟨359, true, (68971/200000)⟩⟩]
def state37 : List Endpoint := [⟨359, true, (68971/200000)⟩, ⟨128, true, (13477/31250)⟩, ⟨125, true, (219997/500000)⟩, ⟨245, true, (301983/1000000)⟩, ⟨235, true, (342509/1000000)⟩, ⟨17, true, (150571/500000)⟩, ⟨59, true, (356639/1000000)⟩, ⟨49, true, (433421/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨359, true, (68971/200000)⟩, ⟨128, true, (13477/31250)⟩, ⟨125, true, (219997/500000)⟩, ⟨245, true, (301983/1000000)⟩, ⟨235, true, (342509/1000000)⟩, ⟨17, true, (150571/500000)⟩, ⟨59, true, (356639/1000000)⟩, ⟨49, true, (433421/1000000)⟩, ⟨39, true, (457337/1000000)⟩, ⟨124, true, (8981/12500)⟩, ⟨89, true, (71859/100000)⟩, ⟨249, true, (114651/250000)⟩, ⟨289, true, (460593/1000000)⟩, ⟨259, true, (266947/1000000)⟩, ⟨37, true, (207907/1000000)⟩, ⟨367, true, (29407/200000)⟩, ⟨478, true, (125017/1000000)⟩, ⟨127, true, (349121/1000000)⟩, ⟨457, true, (115983/1000000)⟩, ⟨79, true, (86629/250000)⟩, ⟨378, true, (58083/500000)⟩, ⟨168, false, (20489/62500)⟩, ⟨467, true, (107531/1000000)⟩, ⟨246, true, (369167/1000000)⟩, ⟨689, true, (374689/1000000)⟩, ⟨678, true, (107697/1000000)⟩, ⟨589, true, (40891/250000)⟩, ⟨248, true, (31037/200000)⟩, ⟨189, true, (353301/1000000)⟩, ⟨123, true, (89993/250000)⟩, ⟨18, true, (25599/62500)⟩, ⟨24, true, (333247/1000000)⟩, ⟨38, true, (61473/500000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (6615734423/12500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 24, 25, 31, 32, 33, 34, 38, 40, 41, 42, 43, 47, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [20, 68, 60], ⟨389, true, (151083/500000)⟩⟩, ⟨.polynomial 68, [23, 17, 26], ⟨468, true, (68049/200000)⟩⟩, ⟨.polynomial 2, [90, 8, 88, 87, 56], ⟨25, true, (122751/500000)⟩⟩, ⟨.polynomial 3, [91, 13, 89, 35, 57], ⟨28, true, (123053/1000000)⟩⟩, ⟨.polynomial 4, [89, 84, 12, 87, 54], ⟨36, true, (3209/20000)⟩⟩, ⟨.polynomial 5, [88, 15, 87, 85, 55], ⟨68, true, (37439/200000)⟩⟩, ⟨.polynomial 69, [35, 33, 85, 15, 48], ⟨234, true, (3883/25000)⟩⟩, ⟨.polynomial 83, [38, 72, 14, 10, 52], ⟨45, true, (192813/1000000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (192813/1000000)⟩, ⟨234, true, (3883/25000)⟩, ⟨68, true, (37439/200000)⟩, ⟨36, true, (3209/20000)⟩, ⟨28, true, (123053/1000000)⟩, ⟨25, true, (122751/500000)⟩, ⟨468, true, (68049/200000)⟩, ⟨389, true, (151083/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 8, [17, 77, 84, 81, 55], ⟨146, true, (46289/250000)⟩⟩, ⟨.polynomial 9, [11, 78, 85, 80, 56], ⟨156, true, (75757/500000)⟩⟩, ⟨.polynomial 78, [19, 73, 85, 77, 54], ⟨149, true, (63161/500000)⟩⟩, ⟨.polynomial 11, [95, 28, 16, 89, 69], ⟨147, true, (85573/500000)⟩⟩, ⟨.polynomial 12, [17, 72, 31, 73, 61], ⟨179, true, (167437/1000000)⟩⟩, ⟨.polynomial 14, [9, 12, 23, 92, 53], ⟨38, true, (15377/125000)⟩⟩, ⟨.polynomial 15, [44, 74, 24, 75, 48], ⟨78, true, (17209/100000)⟩⟩, ⟨.polynomial 79, [94, 43, 16, 14, 55], ⟨138, true, (24123/125000)⟩⟩]
def state39 : List Endpoint := [⟨138, true, (24123/125000)⟩, ⟨78, true, (17209/100000)⟩, ⟨38, true, (15377/125000)⟩, ⟨179, true, (167437/1000000)⟩, ⟨147, true, (85573/500000)⟩, ⟨149, true, (63161/500000)⟩, ⟨156, true, (75757/500000)⟩, ⟨146, true, (46289/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [22, 40, 96, 42, 64], ⟨569, true, (34171/200000)⟩⟩, ⟨.polynomial 16, [46, 100, 86, 14, 93, 102, 69], ⟨236, true, (174029/1000000)⟩⟩, ⟨.polynomial 17, [21, 99, 85, 105, 27, 101, 62], ⟨46, true, (130709/1000000)⟩⟩, ⟨.polynomial 73, [11, 93, 84, 106, 25, 42, 72], ⟨256, true, (196299/1000000)⟩⟩, ⟨.polynomial 58, [46, 104, 30, 38, 26, 36, 71], ⟨479, true, (82157/500000)⟩⟩, ⟨.polynomial 59, [50, 37, 5, 99, 100, 9, 63], ⟨347, true, (99849/1000000)⟩⟩, ⟨.polynomial 21, [8, 84, 21, 103, 32, 91, 76], ⟨168, true, (129429/1000000)⟩⟩, ⟨.polynomial 84, [102, 85, 22, 99, 35, 92, 44], ⟨239, true, (242769/1000000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (242769/1000000)⟩, ⟨168, true, (129429/1000000)⟩, ⟨347, true, (99849/1000000)⟩, ⟨479, true, (82157/500000)⟩, ⟨256, true, (196299/1000000)⟩, ⟨46, true, (130709/1000000)⟩, ⟨236, true, (174029/1000000)⟩, ⟨569, true, (34171/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 22, [55, 85, 102, 54, 108, 25, 60], ⟨27, true, (18457/125000)⟩⟩, ⟨.polynomial 60, [54, 49, 9, 99, 104, 87, 67], ⟨369, true, (102217/500000)⟩⟩, ⟨.polynomial 74, [18, 86, 91, 11, 32, 42, 79], ⟨578, true, (97407/1000000)⟩⟩, ⟨.polynomial 24, [20, 88, 36, 47, 56, 43, 66], ⟨278, true, (82289/500000)⟩⟩, ⟨.polynomial 25, [3, 112, 106], ⟨24, true, (41707/125000)⟩⟩, ⟨.polynomial 26, [24, 110, 98], ⟨13, true, (6929/20000)⟩⟩, ⟨.polynomial 61, [25, 110, 4], ⟨39, true, (114471/250000)⟩⟩, ⟨.polynomial 29, [115, 16, 47], ⟨48, true, (390107/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (390107/1000000)⟩, ⟨39, true, (114471/250000)⟩, ⟨13, true, (6929/20000)⟩, ⟨24, true, (41707/125000)⟩, ⟨278, true, (82289/500000)⟩, ⟨578, true, (97407/1000000)⟩, ⟨369, true, (102217/500000)⟩, ⟨27, true, (18457/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 31, [115, 112, 15], ⟨59, true, (71371/200000)⟩⟩, ⟨.polynomial 32, [114, 27, 10], ⟨18, true, (51203/125000)⟩⟩, ⟨.polynomial 34, [16, 110, 103], ⟨123, true, (360029/1000000)⟩⟩, ⟨.polynomial 75, [15, 111, 25], ⟨125, true, (440813/1000000)⟩⟩, ⟨.polynomial 62, [113, 8, 9], ⟨258, true, (70997/200000)⟩⟩, ⟨.polynomial 81, [15, 105, 16], ⟨349, true, (357163/1000000)⟩⟩, ⟨.polynomial 36, [26, 54, 99], ⟨148, true, (389163/1000000)⟩⟩, ⟨.polynomial 37, [100, 26, 99], ⟨189, true, (353437/1000000)⟩⟩]
def state42 : List Endpoint := [⟨189, true, (353437/1000000)⟩, ⟨148, true, (389163/1000000)⟩, ⟨349, true, (357163/1000000)⟩, ⟨258, true, (70997/200000)⟩, ⟨125, true, (440813/1000000)⟩, ⟨123, true, (360029/1000000)⟩, ⟨18, true, (51203/125000)⟩, ⟨59, true, (71371/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 63, [8, 99], ⟨248, true, (77661/500000)⟩⟩, ⟨.polynomial 64, [58, 82], ⟨279, true, (189869/1000000)⟩⟩, ⟨.polynomial 65, [42, 79], ⟨589, true, (163759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [102, 121, 127, 18, 10, 56, 108], ⟨579, true, (15913/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [101, 118, 124, 131, 129, 48, 44], ⟨356, true, (395539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [102, 119, 125, 132, 37, 48, 110], ⟨456, true, (77499/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [102, 24, 130, 60, 129, 1, 0], ⟨567, true, (71841/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [102, 116, 128, 42, 32, 67, 108], ⟨678, true, (107709/1000000)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (107709/1000000)⟩, ⟨567, true, (71841/500000)⟩, ⟨456, true, (77499/500000)⟩, ⟨356, true, (395539/1000000)⟩, ⟨579, true, (15913/100000)⟩, ⟨589, true, (163759/1000000)⟩, ⟨279, true, (189869/1000000)⟩, ⟨248, true, (77661/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨678, true, (107709/1000000)⟩, ⟨567, true, (71841/500000)⟩, ⟨356, true, (395539/1000000)⟩, ⟨579, true, (15913/100000)⟩, ⟨589, true, (163759/1000000)⟩, ⟨279, true, (189869/1000000)⟩, ⟨248, true, (77661/500000)⟩, ⟨189, true, (353437/1000000)⟩, ⟨148, true, (389163/1000000)⟩, ⟨349, true, (357163/1000000)⟩, ⟨258, true, (70997/200000)⟩, ⟨125, true, (440813/1000000)⟩, ⟨123, true, (360029/1000000)⟩, ⟨18, true, (51203/125000)⟩, ⟨59, true, (71371/200000)⟩, ⟨39, true, (114471/250000)⟩, ⟨13, true, (6929/20000)⟩, ⟨24, true, (41707/125000)⟩, ⟨278, true, (82289/500000)⟩, ⟨578, true, (97407/1000000)⟩, ⟨369, true, (102217/500000)⟩, ⟨239, true, (242769/1000000)⟩, ⟨168, true, (129429/1000000)⟩, ⟨347, true, (99849/1000000)⟩, ⟨479, true, (82157/500000)⟩, ⟨256, true, (196299/1000000)⟩, ⟨46, true, (130709/1000000)⟩, ⟨236, true, (174029/1000000)⟩, ⟨569, true, (34171/200000)⟩, ⟨138, true, (24123/125000)⟩, ⟨38, true, (15377/125000)⟩, ⟨179, true, (167437/1000000)⟩, ⟨147, true, (85573/500000)⟩, ⟨149, true, (63161/500000)⟩, ⟨156, true, (75757/500000)⟩, ⟨146, true, (46289/250000)⟩, ⟨68, true, (37439/200000)⟩, ⟨36, true, (3209/20000)⟩, ⟨28, true, (123053/1000000)⟩, ⟨468, true, (68049/200000)⟩, ⟨389, true, (151083/500000)⟩, ⟨245, true, (301983/1000000)⟩, ⟨124, true, (8981/12500)⟩, ⟨89, true, (71859/100000)⟩, ⟨249, true, (114651/250000)⟩, ⟨289, true, (460593/1000000)⟩, ⟨367, true, (29407/200000)⟩, ⟨457, true, (115983/1000000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨124, false, (868343/1000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 46, 47, 51, 57, 58, 59, 60, 63, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [70, 84, 95, 37, 43, 40, 7], ⟨689, true, (187397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 35, 96, 98, 18, 42, 43], ⟨246, true, (9233/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [69, 36, 97, 99, 100, 49, 34], ⟨467, true, (107547/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [68, 31, 97, 100, 102, 18], ⟨36, true, (160533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [69, 32, 98, 101, 42, 14, 49], ⟨268, true, (1307/6250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [68, 4, 99, 41, 19, 9], ⟨569, true, (42753/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [68, 90, 96, 33, 50, 15, 39], ⟨469, true, (104943/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [69, 91, 97, 34, 18, 93], ⟨156, true, (30327/200000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (30327/200000)⟩, ⟨469, true, (104943/500000)⟩, ⟨569, true, (42753/250000)⟩, ⟨268, true, (1307/6250)⟩, ⟨36, true, (160533/1000000)⟩, ⟨467, true, (107547/1000000)⟩, ⟨246, true, (9233/25000)⟩, ⟨689, true, (187397/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,8, false⟩, [69, 43, 98, 6, 65, 16], ⟨168, false, (81911/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 33, 14, 101, 102, 96, 49], ⟨378, true, (116169/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [68, 29, 28, 101, 111, 107, 46], ⟨67, true, (20809/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [69, 30, 29, 102, 111, 25, 54], ⟨79, true, (346701/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [68, 89, 100, 102, 105, 41, 52], ⟨368, true, (38653/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [68, 88, 18, 31, 54, 94, 93], ⟨457, true, (57993/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [67, 38, 97, 37, 26, 56, 103], ⟨127, true, (69837/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 39, 98, 38, 99, 50, 92], ⟨167, true, (104101/1000000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (104101/1000000)⟩, ⟨127, true, (69837/200000)⟩, ⟨457, true, (57993/500000)⟩, ⟨368, true, (38653/250000)⟩, ⟨79, true, (346701/1000000)⟩, ⟨67, true, (20809/200000)⟩, ⟨378, true, (116169/1000000)⟩, ⟨168, false, (81911/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [64, 17, 62, 101, 103, 97, 55], ⟨478, true, (125081/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [67, 93, 36, 96, 19, 101, 4], ⟨367, true, (73559/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [67, 93, 49, 94, 34, 48, 33], ⟨37, true, (104089/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [68, 94, 50, 95, 31, 112, 40], ⟨237, true, (156577/1000000)⟩⟩, ⟨.polynomial 44, [34, 92], ⟨259, true, (133743/500000)⟩⟩, ⟨.polynomial 46, [64, 93], ⟨289, true, (57583/125000)⟩⟩, ⟨.polynomial 76, [64, 78], ⟨249, true, (229339/500000)⟩⟩, ⟨.polynomial 47, [12, 23], ⟨89, true, (179651/250000)⟩⟩]
def state46 : List Endpoint := [⟨89, true, (179651/250000)⟩, ⟨249, true, (229339/500000)⟩, ⟨289, true, (57583/125000)⟩, ⟨259, true, (133743/500000)⟩, ⟨237, true, (156577/1000000)⟩, ⟨37, true, (104089/500000)⟩, ⟨367, true, (73559/500000)⟩, ⟨478, true, (125081/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨89, true, (179651/250000)⟩, ⟨249, true, (229339/500000)⟩, ⟨289, true, (57583/125000)⟩, ⟨259, true, (133743/500000)⟩, ⟨237, true, (156577/1000000)⟩, ⟨37, true, (104089/500000)⟩, ⟨367, true, (73559/500000)⟩, ⟨478, true, (125081/1000000)⟩, ⟨167, true, (104101/1000000)⟩, ⟨127, true, (69837/200000)⟩, ⟨457, true, (57993/500000)⟩, ⟨79, true, (346701/1000000)⟩, ⟨67, true, (20809/200000)⟩, ⟨378, true, (116169/1000000)⟩, ⟨168, false, (81911/250000)⟩, ⟨156, true, (30327/200000)⟩, ⟨469, true, (104943/500000)⟩, ⟨569, true, (42753/250000)⟩, ⟨268, true, (1307/6250)⟩, ⟨36, true, (160533/1000000)⟩, ⟨467, true, (107547/1000000)⟩, ⟨689, true, (187397/500000)⟩, ⟨678, true, (107709/1000000)⟩, ⟨579, true, (15913/100000)⟩, ⟨589, true, (163759/1000000)⟩, ⟨248, true, (77661/500000)⟩, ⟨189, true, (353437/1000000)⟩, ⟨123, true, (360029/1000000)⟩, ⟨18, true, (51203/125000)⟩, ⟨24, true, (41707/125000)⟩, ⟨369, true, (102217/500000)⟩, ⟨168, true, (129429/1000000)⟩, ⟨256, true, (196299/1000000)⟩, ⟨46, true, (130709/1000000)⟩, ⟨38, true, (15377/125000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨125, false, (40986881757/50000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨58, false, (871146622723/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131657/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (145257824911/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (16250065473/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 27, 28, 30, 31, 36, 37, 41, 44, 46, 49, 50, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [20, 8], ⟨124, true, (359249/500000)⟩⟩, ⟨.polynomial 66, [20, 81, 31], ⟨39, true, (457967/1000000)⟩⟩, ⟨.polynomial 82, [35, 82, 18], ⟨49, true, (86719/200000)⟩⟩, ⟨.polynomial 67, [86, 83, 20], ⟨59, true, (89253/250000)⟩⟩, ⟨.polynomial 50, [85, 16, 12], ⟨17, true, (150573/500000)⟩⟩, ⟨.polynomial 51, [9, 82, 76], ⟨235, true, (342577/1000000)⟩⟩, ⟨.polynomial 52, [84, 83, 16], ⟨245, true, (150993/500000)⟩⟩, ⟨.polynomial 77, [39, 83, 22], ⟨125, true, (220467/500000)⟩⟩]
def state47 : List Endpoint := [⟨125, true, (220467/500000)⟩, ⟨245, true, (150993/500000)⟩, ⟨235, true, (342577/1000000)⟩, ⟨17, true, (150573/500000)⟩, ⟨59, true, (89253/250000)⟩, ⟨49, true, (86719/200000)⟩, ⟨39, true, (457967/1000000)⟩, ⟨124, true, (359249/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 1, [84, 26, 39], ⟨128, true, (431549/1000000)⟩⟩, ⟨.polynomial 53, [80, 78, 32], ⟨359, true, (34513/100000)⟩⟩, ⟨.polynomial 54, [23, 79, 71], ⟨389, true, (302169/1000000)⟩⟩, ⟨.polynomial 68, [31, 18, 33], ⟨468, true, (340337/1000000)⟩⟩, ⟨.polynomial 2, [100, 8, 98, 97, 67], ⟨25, true, (30693/125000)⟩⟩, ⟨.polynomial 3, [101, 13, 99, 47, 68], ⟨28, true, (61539/500000)⟩⟩, ⟨.polynomial 4, [99, 94, 12, 97, 65], ⟨36, true, (32109/200000)⟩⟩, ⟨.polynomial 5, [98, 15, 97, 95, 66], ⟨68, true, (93599/500000)⟩⟩]
def state48 : List Endpoint := [⟨68, true, (93599/500000)⟩, ⟨36, true, (32109/200000)⟩, ⟨28, true, (61539/500000)⟩, ⟨25, true, (30693/125000)⟩, ⟨468, true, (340337/1000000)⟩, ⟨389, true, (302169/1000000)⟩, ⟨359, true, (34513/100000)⟩, ⟨128, true, (431549/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [43, 41, 95, 15, 60], ⟨234, true, (38849/250000)⟩⟩, ⟨.polynomial 83, [46, 83, 14, 10, 64], ⟨45, true, (192923/1000000)⟩⟩, ⟨.polynomial 9, [10, 88, 94, 90, 66], ⟨156, true, (151653/1000000)⟩⟩, ⟨.polynomial 78, [18, 83, 94, 87, 65], ⟨149, true, (31581/250000)⟩⟩, ⟨.polynomial 11, [104, 29, 15, 98, 79], ⟨147, true, (42791/250000)⟩⟩, ⟨.polynomial 12, [16, 82, 32, 83, 71], ⟨179, true, (33497/200000)⟩⟩, ⟨.polynomial 14, [8, 11, 22, 101, 64], ⟨38, true, (123027/1000000)⟩⟩, ⟨.polynomial 15, [51, 84, 23, 85, 59], ⟨78, true, (86049/500000)⟩⟩]
def state49 : List Endpoint := [⟨78, true, (86049/500000)⟩, ⟨38, true, (123027/1000000)⟩, ⟨179, true, (33497/200000)⟩, ⟨147, true, (42791/250000)⟩, ⟨149, true, (31581/250000)⟩, ⟨156, true, (151653/1000000)⟩, ⟨45, true, (192923/1000000)⟩, ⟨234, true, (38849/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [103, 50, 15, 13, 66], ⟨138, true, (193103/1000000)⟩⟩, ⟨.polynomial 80, [21, 46, 105, 49, 74], ⟨569, true, (171079/1000000)⟩⟩, ⟨.polynomial 16, [53, 109, 96, 13, 102, 111, 79], ⟨236, true, (174043/1000000)⟩⟩, ⟨.polynomial 17, [20, 108, 95, 114, 26, 110, 73], ⟨46, true, (130711/1000000)⟩⟩, ⟨.polynomial 58, [52, 112, 28, 38, 24, 35, 80], ⟨479, true, (82209/500000)⟩⟩, ⟨.polynomial 59, [56, 36, 4, 107, 108, 8, 73], ⟨347, true, (99903/1000000)⟩⟩, ⟨.polynomial 21, [7, 93, 19, 111, 30, 100, 85], ⟨168, true, (16179/125000)⟩⟩, ⟨.polynomial 84, [110, 94, 20, 107, 33, 101, 45], ⟨239, true, (242923/1000000)⟩⟩]
def state50 : List Endpoint := [⟨239, true, (242923/1000000)⟩, ⟨168, true, (16179/125000)⟩, ⟨347, true, (99903/1000000)⟩, ⟨479, true, (82209/500000)⟩, ⟨46, true, (130711/1000000)⟩, ⟨236, true, (174043/1000000)⟩, ⟨569, true, (171079/1000000)⟩, ⟨138, true, (193103/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 22, [61, 94, 110, 60, 116, 23, 70], ⟨27, true, (147749/1000000)⟩⟩, ⟨.polynomial 60, [60, 54, 8, 107, 112, 96, 77], ⟨369, true, (204523/1000000)⟩⟩, ⟨.polynomial 74, [16, 95, 100, 10, 30, 41, 88], ⟨578, true, (97507/1000000)⟩⟩, ⟨.polynomial 24, [18, 97, 34, 48, 62, 42, 76], ⟨278, true, (1317/8000)⟩⟩, ⟨.polynomial 25, [3, 120, 114], ⟨24, true, (333749/1000000)⟩⟩, ⟨.polynomial 26, [22, 118, 107], ⟨13, true, (69309/200000)⟩⟩, ⟨.polynomial 61, [23, 118, 4], ⟨39, true, (114517/250000)⟩⟩, ⟨.polynomial 29, [123, 15, 46], ⟨48, true, (390179/1000000)⟩⟩]
def state51 : List Endpoint := [⟨48, true, (390179/1000000)⟩, ⟨39, true, (114517/250000)⟩, ⟨13, true, (69309/200000)⟩, ⟨24, true, (333749/1000000)⟩, ⟨278, true, (1317/8000)⟩, ⟨578, true, (97507/1000000)⟩, ⟨369, true, (204523/1000000)⟩, ⟨27, true, (147749/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨48, true, (390179/1000000)⟩, ⟨39, true, (114517/250000)⟩, ⟨13, true, (69309/200000)⟩, ⟨24, true, (333749/1000000)⟩, ⟨278, true, (1317/8000)⟩, ⟨578, true, (97507/1000000)⟩, ⟨369, true, (204523/1000000)⟩, ⟨27, true, (147749/1000000)⟩, ⟨239, true, (242923/1000000)⟩, ⟨168, true, (16179/125000)⟩, ⟨347, true, (99903/1000000)⟩, ⟨479, true, (82209/500000)⟩, ⟨46, true, (130711/1000000)⟩, ⟨236, true, (174043/1000000)⟩, ⟨569, true, (171079/1000000)⟩, ⟨138, true, (193103/1000000)⟩, ⟨78, true, (86049/500000)⟩, ⟨38, true, (123027/1000000)⟩, ⟨179, true, (33497/200000)⟩, ⟨147, true, (42791/250000)⟩, ⟨149, true, (31581/250000)⟩, ⟨156, true, (151653/1000000)⟩, ⟨45, true, (192923/1000000)⟩, ⟨68, true, (93599/500000)⟩, ⟨36, true, (32109/200000)⟩, ⟨28, true, (61539/500000)⟩, ⟨468, true, (340337/1000000)⟩, ⟨389, true, (302169/1000000)⟩, ⟨359, true, (34513/100000)⟩, ⟨245, true, (150993/500000)⟩, ⟨235, true, (342577/1000000)⟩, ⟨17, true, (150573/500000)⟩, ⟨124, true, (359249/500000)⟩, ⟨89, true, (179651/250000)⟩, ⟨249, true, (229339/500000)⟩, ⟨289, true, (57583/125000)⟩, ⟨259, true, (133743/500000)⟩, ⟨37, true, (104089/500000)⟩, ⟨367, true, (73559/500000)⟩, ⟨167, true, (104101/1000000)⟩, ⟨127, true, (69837/200000)⟩, ⟨457, true, (57993/500000)⟩, ⟨67, true, (20809/200000)⟩, ⟨378, true, (116169/1000000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨349, false, (386021087107/500000000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨129, false, (116660396091/250000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨123, false, (626710061733/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 30, 33, 34, 35, 39, 40, 41, 42, 43, 45, 46, 48, 49, 50, 52, 53, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [87, 85, 14], ⟨59, true, (357079/1000000)⟩⟩, ⟨.polynomial 32, [87, 24, 10], ⟨18, true, (40963/100000)⟩⟩, ⟨.polynomial 34, [15, 83, 78], ⟨123, true, (360043/1000000)⟩⟩, ⟨.polynomial 62, [85, 7, 8], ⟨258, true, (88783/250000)⟩⟩, ⟨.polynomial 81, [14, 79, 15], ⟨349, true, (357321/1000000)⟩⟩, ⟨.polynomial 37, [74, 23, 73], ⟨189, true, (70697/200000)⟩⟩, ⟨.polynomial 63, [6, 73], ⟨248, true, (3107/20000)⟩⟩, ⟨.polynomial 64, [47, 59], ⟨279, true, (11869/62500)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (11869/62500)⟩, ⟨248, true, (3107/20000)⟩, ⟨189, true, (70697/200000)⟩, ⟨349, true, (357321/1000000)⟩, ⟨258, true, (88783/250000)⟩, ⟨123, true, (360043/1000000)⟩, ⟨18, true, (40963/100000)⟩, ⟨59, true, (357079/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 65, [36, 56], ⟨589, true, (16389/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [76, 92, 97, 16, 8, 45, 82], ⟨579, true, (31849/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [75, 89, 95, 101, 99, 40, 38], ⟨356, true, (79127/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [76, 90, 96, 102, 33, 40, 84], ⟨456, true, (155021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [76, 22, 100, 49, 99, 1, 0], ⟨567, true, (143719/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 89, 99, 37, 29, 56, 82], ⟨678, true, (107711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [77, 90, 100, 38, 47, 41, 8], ⟨689, true, (187409/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 36, 101, 102, 103, 56, 34], ⟨467, true, (2151/20000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (2151/20000)⟩, ⟨689, true, (187409/500000)⟩, ⟨678, true, (107711/1000000)⟩, ⟨567, true, (143719/1000000)⟩, ⟨456, true, (155021/1000000)⟩, ⟨356, true, (79127/200000)⟩, ⟨579, true, (31849/200000)⟩, ⟨589, true, (16389/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [75, 30, 101, 103, 105, 17], ⟨36, true, (2007/12500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [76, 31, 102, 104, 42, 13, 52], ⟨268, true, (209171/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [75, 3, 103, 41, 17, 9], ⟨569, true, (42783/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [75, 95, 100, 32, 53, 14, 39], ⟨469, true, (209921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 31, 12, 103, 104, 98, 47], ⟨378, true, (11617/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [75, 26, 25, 103, 111, 20, 54], ⟨79, true, (173377/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [74, 92, 101, 103, 106, 37, 49], ⟨368, true, (38659/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [72, 34, 98, 33, 20, 55, 103], ⟨127, true, (349201/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (349201/1000000)⟩, ⟨368, true, (38659/250000)⟩, ⟨79, true, (173377/500000)⟩, ⟨378, true, (11617/100000)⟩, ⟨469, true, (209921/1000000)⟩, ⟨569, true, (42783/250000)⟩, ⟨268, true, (209171/1000000)⟩, ⟨36, true, (2007/12500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨127, true, (349201/1000000)⟩, ⟨368, true, (38659/250000)⟩, ⟨79, true, (173377/500000)⟩, ⟨378, true, (11617/100000)⟩, ⟨469, true, (209921/1000000)⟩, ⟨569, true, (42783/250000)⟩, ⟨268, true, (209171/1000000)⟩, ⟨36, true, (2007/12500)⟩, ⟨467, true, (2151/20000)⟩, ⟨689, true, (187409/500000)⟩, ⟨678, true, (107711/1000000)⟩, ⟨567, true, (143719/1000000)⟩, ⟨356, true, (79127/200000)⟩, ⟨579, true, (31849/200000)⟩, ⟨589, true, (16389/100000)⟩, ⟨248, true, (3107/20000)⟩, ⟨189, true, (70697/200000)⟩, ⟨123, true, (360043/1000000)⟩, ⟨18, true, (40963/100000)⟩, ⟨59, true, (357079/1000000)⟩, ⟨39, true, (114517/250000)⟩, ⟨13, true, (69309/200000)⟩, ⟨24, true, (333749/1000000)⟩, ⟨578, true, (97507/1000000)⟩, ⟨369, true, (204523/1000000)⟩, ⟨239, true, (242923/1000000)⟩, ⟨168, true, (16179/125000)⟩, ⟨46, true, (130711/1000000)⟩, ⟨38, true, (123027/1000000)⟩, ⟨179, true, (33497/200000)⟩, ⟨68, true, (93599/500000)⟩, ⟨468, true, (340337/1000000)⟩, ⟨245, true, (150993/500000)⟩, ⟨17, true, (150573/500000)⟩, ⟨89, true, (179651/250000)⟩, ⟨367, true, (73559/500000)⟩, ⟨167, true, (104101/1000000)⟩, ⟨67, true, (20809/200000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨189, false, (609680729253/1000000000000)⟩, ⟨158, false, (809384617197/1000000000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨249, false, (83955430367/100000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨27, false, (44168699783/125000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (63568606501/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 36, 41, 42, 47, 50, 53, 55, 57, 62, 63, 66, 68, 69, 70, 71, 72, 74, 75, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [38, 11, 35, 68, 69, 65, 31], ⟨478, true, (125093/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 61, 24, 64, 13, 68, 2], ⟨367, true, (2299/15625)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [41, 61, 31, 62, 23, 30, 22], ⟨37, true, (52057/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [42, 62, 32, 63, 21, 37], ⟨78, true, (172099/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [43, 63, 33, 64, 21, 79, 29], ⟨237, true, (156603/1000000)⟩⟩, ⟨.polynomial 44, [24, 61], ⟨259, true, (133827/500000)⟩⟩, ⟨.polynomial 46, [40, 62], ⟨289, true, (460673/1000000)⟩⟩, ⟨.polynomial 47, [44, 17], ⟨89, true, (359303/500000)⟩⟩]
def state55 : List Endpoint := [⟨89, true, (359303/500000)⟩, ⟨289, true, (460673/1000000)⟩, ⟨259, true, (133827/500000)⟩, ⟨237, true, (156603/1000000)⟩, ⟨78, true, (172099/1000000)⟩, ⟨37, true, (52057/250000)⟩, ⟨367, true, (2299/15625)⟩, ⟨478, true, (125093/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [16, 44], ⟨124, true, (718501/1000000)⟩⟩, ⟨.polynomial 66, [16, 85, 33], ⟨39, true, (458083/1000000)⟩⟩, ⟨.polynomial 82, [37, 86, 14], ⟨49, true, (13551/31250)⟩⟩, ⟨.polynomial 67, [89, 87, 16], ⟨59, true, (89283/250000)⟩⟩, ⟨.polynomial 51, [7, 85, 80], ⟨235, true, (342603/1000000)⟩⟩, ⟨.polynomial 1, [85, 19, 39], ⟨128, true, (431603/1000000)⟩⟩, ⟨.polynomial 53, [82, 80, 27], ⟨359, true, (69049/200000)⟩⟩, ⟨.polynomial 54, [18, 81, 74], ⟨389, true, (30217/100000)⟩⟩]
def state56 : List Endpoint := [⟨389, true, (30217/100000)⟩, ⟨359, true, (69049/200000)⟩, ⟨128, true, (431603/1000000)⟩, ⟨235, true, (342603/1000000)⟩, ⟨59, true, (89283/250000)⟩, ⟨49, true, (13551/31250)⟩, ⟨39, true, (458083/1000000)⟩, ⟨124, true, (718501/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 68, [24, 15, 26], ⟨468, true, (170177/500000)⟩⟩, ⟨.polynomial 2, [100, 5, 98, 97, 70], ⟨25, true, (122779/500000)⟩⟩, ⟨.polynomial 3, [101, 10, 99, 46, 71], ⟨28, true, (61541/500000)⟩⟩, ⟨.polynomial 4, [99, 95, 9, 97, 69], ⟨36, true, (160563/1000000)⟩⟩, ⟨.polynomial 69, [37, 35, 95, 11, 65], ⟨234, true, (38853/250000)⟩⟩, ⟨.polynomial 83, [43, 85, 10, 53, 68], ⟨45, true, (96473/500000)⟩⟩, ⟨.polynomial 11, [101, 22, 55, 96, 79], ⟨147, true, (5349/31250)⟩⟩, ⟨.polynomial 12, [56, 82, 25, 83, 72], ⟨179, true, (167499/1000000)⟩⟩]
def state57 : List Endpoint := [⟨179, true, (167499/1000000)⟩, ⟨147, true, (5349/31250)⟩, ⟨45, true, (96473/500000)⟩, ⟨234, true, (38853/250000)⟩, ⟨36, true, (160563/1000000)⟩, ⟨28, true, (61541/500000)⟩, ⟨25, true, (122779/500000)⟩, ⟨468, true, (170177/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨179, true, (167499/1000000)⟩, ⟨147, true, (5349/31250)⟩, ⟨45, true, (96473/500000)⟩, ⟨234, true, (38853/250000)⟩, ⟨36, true, (160563/1000000)⟩, ⟨28, true, (61541/500000)⟩, ⟨25, true, (122779/500000)⟩, ⟨468, true, (170177/500000)⟩, ⟨389, true, (30217/100000)⟩, ⟨359, true, (69049/200000)⟩, ⟨128, true, (431603/1000000)⟩, ⟨235, true, (342603/1000000)⟩, ⟨59, true, (89283/250000)⟩, ⟨124, true, (718501/1000000)⟩, ⟨89, true, (359303/500000)⟩, ⟨289, true, (460673/1000000)⟩, ⟨259, true, (133827/500000)⟩, ⟨78, true, (172099/1000000)⟩, ⟨37, true, (52057/250000)⟩, ⟨367, true, (2299/15625)⟩, ⟨478, true, (125093/1000000)⟩, ⟨378, true, (11617/100000)⟩, ⟨689, true, (187409/500000)⟩, ⟨678, true, (107711/1000000)⟩, ⟨589, true, (16389/100000)⟩, ⟨189, true, (70697/200000)⟩, ⟨123, true, (360043/1000000)⟩, ⟨18, true, (40963/100000)⟩, ⟨24, true, (333749/1000000)⟩, ⟨68, true, (93599/500000)⟩, ⟨245, true, (150993/500000)⟩, ⟨17, true, (150573/500000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨134, false, (868343/1000000)⟩, ⟨289, false, (845509142831/1000000000000)⟩, ⟨128, false, (78985540611/100000000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨49, false, (403056924209/500000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨34, false, (809474834823/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 23, 27, 33, 34, 38, 40, 41, 42, 46, 54, 56, 57, 62, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 14, [5, 8, 14, 64, 36], ⟨38, true, (30757/250000)⟩⟩, ⟨.polynomial 79, [65, 26, 11, 9, 37], ⟨138, true, (24141/125000)⟩⟩, ⟨.polynomial 80, [14, 24, 67, 26, 41], ⟨569, true, (34231/200000)⟩⟩, ⟨.polynomial 16, [29, 70, 59, 9, 64, 72, 45], ⟨236, true, (174047/1000000)⟩⟩, ⟨.polynomial 59, [30, 24, 2, 67, 68, 5, 41], ⟨347, true, (49957/500000)⟩⟩, ⟨.polynomial 21, [4, 56, 13, 71, 19, 61, 49], ⟨168, true, (129433/1000000)⟩⟩, ⟨.polynomial 22, [34, 56, 69, 33, 74, 16, 39], ⟨27, true, (18471/125000)⟩⟩, ⟨.polynomial 60, [33, 29, 5, 66, 71, 58, 44], ⟨369, true, (3196/15625)⟩⟩]
def state58 : List Endpoint := [⟨369, true, (3196/15625)⟩, ⟨27, true, (18471/125000)⟩, ⟨168, true, (129433/1000000)⟩, ⟨347, true, (49957/500000)⟩, ⟨236, true, (174047/1000000)⟩, ⟨569, true, (34231/200000)⟩, ⟨138, true, (24141/125000)⟩, ⟨38, true, (30757/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 74, [10, 57, 61, 25, 20, 28, 51], ⟨578, true, (48767/500000)⟩⟩, ⟨.polynomial 24, [12, 59, 22, 30, 35, 29, 44], ⟨278, true, (32927/200000)⟩⟩, ⟨.polynomial 25, [3, 78, 73], ⟨24, true, (41721/125000)⟩⟩, ⟨.polynomial 61, [15, 76, 3], ⟨39, true, (458107/1000000)⟩⟩, ⟨.polynomial 31, [79, 77, 9], ⟨59, true, (71431/200000)⟩⟩, ⟨.polynomial 32, [79, 42, 7], ⟨18, true, (409631/1000000)⟩⟩, ⟨.polynomial 34, [10, 75, 70], ⟨123, true, (360047/1000000)⟩⟩, ⟨.polynomial 62, [77, 5, 6], ⟨258, true, (355169/1000000)⟩⟩]
def state59 : List Endpoint := [⟨258, true, (355169/1000000)⟩, ⟨123, true, (360047/1000000)⟩, ⟨18, true, (409631/1000000)⟩, ⟨59, true, (71431/200000)⟩, ⟨39, true, (458107/1000000)⟩, ⟨24, true, (41721/125000)⟩, ⟨278, true, (32927/200000)⟩, ⟨578, true, (48767/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 37, [66, 16, 65], ⟨189, true, (353499/1000000)⟩⟩, ⟨.polynomial 65, [26, 51], ⟨589, true, (20493/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [66, 81, 86, 11, 5, 34, 71], ⟨579, true, (79641/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 78, 84, 90, 88, 30, 28], ⟨356, true, (197837/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [67, 79, 85, 91, 22, 50, 73], ⟨456, true, (77513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [67, 16, 89, 39, 88, 1, 0], ⟨567, true, (143729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 78, 88, 26, 36, 30, 5], ⟨689, true, (46853/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 20, 88, 90, 92, 11], ⟨36, true, (80283/500000)⟩⟩]
def state60 : List Endpoint := [⟨36, true, (80283/500000)⟩, ⟨689, true, (46853/125000)⟩, ⟨567, true, (143729/1000000)⟩, ⟨456, true, (77513/500000)⟩, ⟨356, true, (197837/500000)⟩, ⟨579, true, (79641/500000)⟩, ⟨589, true, (20493/125000)⟩, ⟨189, true, (353499/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨36, true, (80283/500000)⟩, ⟨689, true, (46853/125000)⟩, ⟨567, true, (143729/1000000)⟩, ⟨579, true, (79641/500000)⟩, ⟨589, true, (20493/125000)⟩, ⟨258, true, (355169/1000000)⟩, ⟨123, true, (360047/1000000)⟩, ⟨18, true, (409631/1000000)⟩, ⟨59, true, (71431/200000)⟩, ⟨24, true, (41721/125000)⟩, ⟨278, true, (32927/200000)⟩, ⟨578, true, (48767/500000)⟩, ⟨369, true, (3196/15625)⟩, ⟨168, true, (129433/1000000)⟩, ⟨569, true, (34231/200000)⟩, ⟨28, true, (61541/500000)⟩, ⟨468, true, (170177/500000)⟩, ⟨389, true, (30217/100000)⟩, ⟨89, true, (359303/500000)⟩, ⟨289, true, (460673/1000000)⟩, ⟨78, true, (172099/1000000)⟩, ⟨367, true, (2299/15625)⟩, ⟨678, true, (107711/1000000)⟩, ⟨68, true, (93599/500000)⟩, ⟨17, true, (150573/500000)⟩, ⟨356, false, (716739/1000000)⟩, ⟨148, false, (73949/100000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨258, false, (793116739913/1000000000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨78, false, (89932585939/250000000000)⟩, ⟨59, false, (38458720847/62500000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨29, false, (180938267/390625000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 29, 31, 32, 38, 39, 41, 43, 47, 53, 55, 56, 57, 58, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [31, 14, 52, 54, 15, 5, 19], ⟨268, true, (10459/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [30, 2, 53, 24, 9, 5], ⟨569, true, (171173/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [30, 13, 12, 51, 59, 10, 20], ⟨79, true, (346771/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [28, 5, 24, 47, 48, 44, 19], ⟨478, true, (25019/200000)⟩⟩, ⟨.polynomial 44, [12, 39], ⟨259, true, (267711/1000000)⟩⟩, ⟨.polynomial 66, [5, 57, 17], ⟨39, true, (45811/100000)⟩⟩, ⟨.polynomial 85, [61, 26, 2], ⟨48, true, (195097/500000)⟩⟩, ⟨.polynomial 67, [61, 59, 5], ⟨59, true, (357173/1000000)⟩⟩]
def state61 : List Endpoint := [⟨59, true, (357173/1000000)⟩, ⟨48, true, (195097/500000)⟩, ⟨39, true, (45811/100000)⟩, ⟨259, true, (267711/1000000)⟩, ⟨478, true, (25019/200000)⟩, ⟨79, true, (346771/1000000)⟩, ⟨569, true, (171173/1000000)⟩, ⟨268, true, (10459/50000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 1, [56, 7, 21], ⟨128, true, (431613/1000000)⟩⟩, ⟨.polynomial 53, [53, 51, 12], ⟨359, true, (172641/500000)⟩⟩, ⟨.polynomial 2, [68, 2, 67, 66, 43], ⟨25, true, (245563/1000000)⟩⟩, ⟨.polynomial 4, [67, 63, 5, 65, 42], ⟨36, true, (160567/1000000)⟩⟩, ⟨.polynomial 12, [36, 49, 9, 50, 42], ⟨179, true, (10469/62500)⟩⟩, ⟨.polynomial 80, [5, 14, 65, 17, 42], ⟨569, true, (171181/1000000)⟩⟩, ⟨.polynomial 16, [20, 68, 57, 3, 62, 70, 46], ⟨236, true, (5439/31250)⟩⟩, ⟨.polynomial 22, [24, 53, 65, 22, 70, 6, 41], ⟨27, true, (36943/250000)⟩⟩]
def state62 : List Endpoint := [⟨27, true, (36943/250000)⟩, ⟨236, true, (5439/31250)⟩, ⟨569, true, (171181/1000000)⟩, ⟨179, true, (10469/62500)⟩, ⟨36, true, (160567/1000000)⟩, ⟨25, true, (245563/1000000)⟩, ⟨359, true, (172641/500000)⟩, ⟨128, true, (431613/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨27, true, (36943/250000)⟩, ⟨236, true, (5439/31250)⟩, ⟨569, true, (171181/1000000)⟩, ⟨179, true, (10469/62500)⟩, ⟨36, true, (160567/1000000)⟩, ⟨359, true, (172641/500000)⟩, ⟨48, true, (195097/500000)⟩, ⟨259, true, (267711/1000000)⟩, ⟨389, true, (30217/100000)⟩, ⟨89, true, (359303/500000)⟩, ⟨678, true, (107711/1000000)⟩, ⟨68, true, (93599/500000)⟩, ⟨389, false, (33575839237/62500000000)⟩, ⟨89, false, (871145402827/1000000000000)⟩, ⟨15, false, (646489854367/1000000000000)⟩, ⟨39, false, (6420656461/7812500000)⟩, ⟨13, false, (646489854367/1000000000000)⟩, ⟨24, false, (615689554883/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (472103339/781250000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 6, 9, 11, 33, 34, 38, 39, 43, 45, 48, 49, 50, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 31, [33, 31, 2], ⟨59, true, (357181/1000000)⟩⟩, ⟨.polynomial 34, [2, 29, 24], ⟨123, true, (22503/62500)⟩⟩, ⟨.polynomial 37, [21, 5, 20], ⟨189, true, (11047/31250)⟩⟩, ⟨.polynomial 65, [8, 15], ⟨589, true, (81981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [21, 33, 38, 4, 3, 11, 25], ⟨579, true, (79647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [21, 28, 37, 9, 14, 13, 2], ⟨689, true, (14993/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [19, 0, 37, 17, 5, 2], ⟨569, true, (171187/1000000)⟩⟩, ⟨.polynomial 67, [40, 38, 0], ⟨59, true, (357187/1000000)⟩⟩]
def state63 : List Endpoint := [⟨59, true, (357187/1000000)⟩, ⟨569, true, (171187/1000000)⟩, ⟨689, true, (14993/40000)⟩, ⟨579, true, (79647/500000)⟩, ⟨589, true, (81981/500000)⟩, ⟨189, true, (11047/31250)⟩, ⟨123, true, (22503/62500)⟩, ⟨59, true, (357181/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 53, [32, 30, 3], ⟨359, true, (172647/500000)⟩⟩, ⟨.polynomial 2, [46, 1, 45, 44, 24], ⟨25, true, (61391/250000)⟩⟩, ⟨.polynomial 80, [2, 4, 41, 6, 23], ⟨569, true, (171189/1000000)⟩⟩, ⟨.polynomial 16, [9, 44, 34, 1, 39, 46, 25], ⟨236, true, (174049/1000000)⟩⟩, ⟨.polynomial 31, [45, 43, 1], ⟨59, true, (357189/1000000)⟩⟩, ⟨.polynomial 34, [1, 41, 36], ⟨123, true, (360049/1000000)⟩⟩, ⟨.polynomial 65, [5, 26], ⟨589, true, (163967/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [28, 9, 46, 26, 2, 0], ⟨569, true, (171191/1000000)⟩⟩]
def state64 : List Endpoint := [⟨569, true, (171191/1000000)⟩, ⟨589, true, (163967/1000000)⟩, ⟨123, true, (360049/1000000)⟩, ⟨59, true, (357189/1000000)⟩, ⟨236, true, (174049/1000000)⟩, ⟨569, true, (171189/1000000)⟩, ⟨25, true, (61391/250000)⟩, ⟨359, true, (172647/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨569, true, (171191/1000000)⟩, ⟨123, true, (360049/1000000)⟩, ⟨48, true, (195097/500000)⟩, ⟨89, true, (359303/500000)⟩, ⟨678, true, (107711/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩]
theorem retainChecked65 : references state64 [0, 2, 22, 25, 26, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 52] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [15, 14, 0], ⟨59, true, (357191/1000000)⟩⟩]
def state65 : List Endpoint := [⟨59, true, (357191/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-195097/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-359303/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-357191/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-360049/1000000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-107711/1000000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (195097/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((195097/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (359303/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((359303/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (357191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((357191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (360049/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((360049/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (107711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((107711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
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
  · have he := p.projected_budgets.2.t2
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
  · have he := p.lower_support_cost
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((129467/1000000),(399411/1000000)), ((38947/250000),(114859/250000)), ((624273/1000000),(174823/200000)), ((519629/1000000),(173643/200000)), ((72331/125000),(174823/200000)), ((620051/1000000),(173643/200000)), ((15239/100000),(2307/6250)), ((387569/1000000),(610487/1000000)), ((471309/1000000),(390561/500000)), ((7661/25000),(61073/125000)), ((825447/1000000),1), ((25893/200000),(352607/1000000)), ((84217/500000),(463831/1000000)), ((848041/1000000),1)]

def box0 : Box := [((16107/125000),(5003/12500)), ((76567/500000),(229801/500000)), ((624181/1000000),(874241/1000000)), ((519047/1000000),(868343/1000000)), ((144477/250000),(874241/1000000)), ((61997/100000),(868343/1000000)), ((15223/100000),(371751/1000000)), ((48333/125000),(610931/1000000)), ((18819/40000),(195313/250000)), ((38091/125000),(61073/125000)), ((824897/1000000),1), ((16121/125000),(44213/125000)), ((167883/1000000),(58027/125000)), ((42373/50000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(76567/500000)⟩, ⟨1,3,true,(519047/1000000)⟩, ⟨2,10,true,(824897/1000000)⟩, ⟨2,13,true,(42373/50000)⟩, ⟨3,4,true,(144477/250000)⟩, ⟨3,12,false,(58027/125000)⟩, ⟨4,11,true,(16121/125000)⟩, ⟨5,1,false,(229801/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((16107/125000),(399801/1000000)), ((76567/500000),(229801/500000)), ((624181/1000000),(874219/1000000)), ((519047/1000000),(868343/1000000)), ((144477/250000),(874241/1000000)), ((61997/100000),(868263/1000000)), ((15223/100000),(371751/1000000)), ((96731/250000),(61069/100000)), ((18819/40000),(195313/250000)), ((305813/1000000),(61073/125000)), ((824897/1000000),1), ((16121/125000),(44099/125000)), ((84147/500000),(58027/125000)), ((42373/50000),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(84147/500000)⟩, ⟨7,2,false,(874219/1000000)⟩, ⟨8,5,false,(868263/1000000)⟩, ⟨9,7,false,(61069/100000)⟩, ⟨10,9,true,(305813/1000000)⟩, ⟨10,11,false,(44099/125000)⟩, ⟨11,0,false,(399801/1000000)⟩, ⟨11,7,true,(96731/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((32243/250000),(399801/1000000)), ((76567/500000),(229801/500000)), ((624181/1000000),(174841/200000)), ((519047/1000000),(868263/1000000)), ((144477/250000),(874219/1000000)), ((61997/100000),(868263/1000000)), ((152299/1000000),(18471/50000)), ((96731/250000),(61069/100000)), ((471089/1000000),(78123/100000)), ((305813/1000000),(61073/125000)), ((824897/1000000),1), ((16121/125000),(44099/125000)), ((84147/500000),(58027/125000)), ((42373/50000),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(152299/1000000)⟩, ⟨13,6,false,(18471/50000)⟩, ⟨14,8,false,(78123/100000)⟩, ⟨15,8,true,(471089/1000000)⟩, ⟨16,3,false,(868263/1000000)⟩, ⟨17,4,false,(874219/1000000)⟩, ⟨18,0,true,(32243/250000)⟩, ⟨19,2,false,(174841/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((32243/250000),(399801/1000000)), ((249/1600),(229801/500000)), ((624239/1000000),(174841/200000)), ((259581/500000),(868263/1000000)), ((578373/1000000),(174841/200000)), ((154999/250000),(868263/1000000)), ((152299/1000000),(18471/50000)), ((96731/250000),(61069/100000)), ((471089/1000000),(78123/100000)), ((305813/1000000),(61073/125000)), ((412503/500000),1), ((16121/125000),(44099/125000)), ((84147/500000),(58027/125000)), ((105947/125000),1)]
def cutGroup3 : List Cut := [⟨20,4,false,(174841/200000)⟩, ⟨21,2,true,(624239/1000000)⟩, ⟨21,5,true,(154999/250000)⟩, ⟨0,1,true,(249/1600)⟩, ⟨1,3,true,(259581/500000)⟩, ⟨2,10,true,(412503/500000)⟩, ⟨2,13,true,(105947/125000)⟩, ⟨3,4,true,(578373/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((32243/250000),(399801/1000000)), ((249/1600),(57441/125000)), ((624239/1000000),(54633/62500)), ((259581/500000),(868263/1000000)), ((578373/1000000),(174841/200000)), ((154999/250000),(173649/200000)), ((152299/1000000),(18471/50000)), ((96731/250000),(30529/50000)), ((471089/1000000),(78123/100000)), ((306293/1000000),(61073/125000)), ((412503/500000),1), ((129421/1000000),(44099/125000)), ((168351/1000000),(232063/500000)), ((105947/125000),1)]
def cutGroup4 : List Cut := [⟨3,12,false,(232063/500000)⟩, ⟨4,11,true,(129421/1000000)⟩, ⟨5,1,false,(57441/125000)⟩, ⟨6,12,true,(168351/1000000)⟩, ⟨7,2,false,(54633/62500)⟩, ⟨8,5,false,(173649/200000)⟩, ⟨9,7,false,(30529/50000)⟩, ⟨10,9,true,(306293/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((32243/250000),(999/2500)), ((249/1600),(57441/125000)), ((624239/1000000),(54633/62500)), ((259581/500000),(173649/200000)), ((578373/1000000),(174841/200000)), ((154999/250000),(173649/200000)), ((38091/250000),(46167/125000)), ((387099/1000000),(30529/50000)), ((471167/1000000),(390583/500000)), ((306293/1000000),(61073/125000)), ((412503/500000),1), ((129421/1000000),(176343/500000)), ((168351/1000000),(232063/500000)), ((105947/125000),1)]
def cutGroup5 : List Cut := [⟨10,11,false,(176343/500000)⟩, ⟨11,0,false,(999/2500)⟩, ⟨11,7,true,(387099/1000000)⟩, ⟨12,6,true,(38091/250000)⟩, ⟨13,6,false,(46167/125000)⟩, ⟨14,8,false,(390583/500000)⟩, ⟨15,8,true,(471167/1000000)⟩, ⟨16,3,false,(173649/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((25887/200000),(999/2500)), ((38947/250000),(57441/125000)), ((312131/500000),(54633/62500)), ((259581/500000),(868231/1000000)), ((578373/1000000),(54633/62500)), ((620051/1000000),(868231/1000000)), ((38091/250000),(46167/125000)), ((387099/1000000),(30529/50000)), ((471167/1000000),(390583/500000)), ((306293/1000000),(61073/125000)), ((412503/500000),1), ((25887/200000),(176343/500000)), ((168351/1000000),(232063/500000)), ((105947/125000),1)]
def cutGroup6 : List Cut := [⟨17,4,false,(54633/62500)⟩, ⟨18,0,true,(25887/200000)⟩, ⟨22,11,true,(25887/200000)⟩, ⟨23,3,false,(868231/1000000)⟩, ⟨24,5,false,(868231/1000000)⟩, ⟨21,2,true,(312131/500000)⟩, ⟨21,5,true,(620051/1000000)⟩, ⟨0,1,true,(38947/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25887/200000),(999/2500)), ((38947/250000),(114859/250000)), ((312131/500000),(54633/62500)), ((519629/1000000),(868231/1000000)), ((72331/125000),(54633/62500)), ((620051/1000000),(868231/1000000)), ((38091/250000),(46167/125000)), ((387099/1000000),(30529/50000)), ((471167/1000000),(390583/500000)), ((306293/1000000),(61073/125000)), ((825447/1000000),1), ((25893/200000),(176343/500000)), ((84217/500000),(463831/1000000)), ((848041/1000000),1)]
def cutGroup7 : List Cut := [⟨1,3,true,(519629/1000000)⟩, ⟨2,10,true,(825447/1000000)⟩, ⟨2,13,true,(848041/1000000)⟩, ⟨3,4,true,(72331/125000)⟩, ⟨3,12,false,(463831/1000000)⟩, ⟨4,11,true,(25893/200000)⟩, ⟨5,1,false,(114859/250000)⟩, ⟨6,12,true,(84217/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25887/200000),(399411/1000000)), ((38947/250000),(114859/250000)), ((312131/500000),(174823/200000)), ((519629/1000000),(868231/1000000)), ((72331/125000),(54633/62500)), ((620051/1000000),(173643/200000)), ((15239/100000),(46167/125000)), ((387569/1000000),(610487/1000000)), ((471167/1000000),(390583/500000)), ((7661/25000),(61073/125000)), ((825447/1000000),1), ((25893/200000),(352607/1000000)), ((84217/500000),(463831/1000000)), ((848041/1000000),1)]
def cutGroup8 : List Cut := [⟨7,2,false,(174823/200000)⟩, ⟨8,5,false,(173643/200000)⟩, ⟨9,7,false,(610487/1000000)⟩, ⟨10,9,true,(7661/25000)⟩, ⟨10,11,false,(352607/1000000)⟩, ⟨11,0,false,(399411/1000000)⟩, ⟨11,7,true,(387569/1000000)⟩, ⟨12,6,true,(15239/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨13,6,false,(2307/6250)⟩, ⟨14,8,false,(390561/500000)⟩, ⟨15,8,true,(471309/1000000)⟩, ⟨16,3,false,(173643/200000)⟩, ⟨17,4,false,(174823/200000)⟩, ⟨18,0,true,(129467/1000000)⟩, ⟨21,2,true,(624273/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state65, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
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
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  exact coordinate_bounds p hbox hs hstate65


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-53489326667/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-48190240621/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,5,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-170082154907/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-17746544781/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((2472228633/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-148151433363/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-153547278199/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((7643420889/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-7921464113/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-363679249/1600000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((773794729/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-30271519973/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-88527528341/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-231778379391/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((25021873103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-5933961533/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (6,8,1) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨138, false, (68291855877/125000000000)⟩, ⟨359, false, (705681/1000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨124, false, (173643/200000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨17, false, (72131539407/125000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨35, false, (174823/200000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (153547278199/1000000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (20899138293/50000000000)⟩, ⟨249, true, (448478835447/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (9540019577/50000000000)⟩, ⟨39, true, (86835497091/250000000000)⟩, ⟨38, true, (93728763927/1000000000000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (303748997483/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((303748997483/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (80877758139/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((80877758139/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (591/800) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((591/800))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (536459022273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((536459022273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (68291855877/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((68291855877/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (705681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((705681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (154298651477/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((154298651477/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (173643/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((173643/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (84257478561/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((84257478561/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (18530072197/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((18530072197/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (24621545653/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((24621545653/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (7894664301/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((7894664301/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (163893305597/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((163893305597/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (418820385833/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((418820385833/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (173643/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((173643/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (124732455261/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((124732455261/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (435266963831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((435266963831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (89779640561/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((89779640561/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (72131539407/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((72131539407/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (614318597973/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((614318597973/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (87053474823/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((87053474823/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (32287535401/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((32287535401/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (201204113423/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((201204113423/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (184687/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((184687/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (205249190343/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((205249190343/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (32287535401/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((32287535401/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174823/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174823/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (40459980423/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((40459980423/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (92238282269/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((92238282269/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (35295800557/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((35295800557/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (38424777159/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((38424777159/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (255146499857/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-255146499857/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (26357/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-26357/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (187091421/320000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-187091421/320000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (53227062347/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-53227062347/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (153547278199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-153547278199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20899138293/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20899138293/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (448478835447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-448478835447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (20913497171/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-20913497171/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (9540019577/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-9540019577/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (86835497091/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-86835497091/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (93728763927/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-93728763927/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (969679797/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-969679797/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (1,[78, 179]), (-1,[79, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(-1,[67, 789]), (1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 0 3 8 9
def clause : Clause := [[(-1,[38, 269]), (-1,[389, 26]), (-1,[89, 236]), (1,[39, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 0 2 4 7
def clause : Clause := [[(-1,[24, 178]), (-1,[247, 18]), (-1,[47, 128]), (1,[27, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,3,8,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1375929/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,1,8,9⟩
def clause : Clause := [[(-1,[123, 289]), (-1,[238, 129]), (1,[239, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨9,0,5,6,8⟩
def clause : Clause := [[(-1,[59, 689]), (-1,[69, 589]), (1,[89, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (38/125) (113/200) (38/125) (1375929/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (113/200) (319951105921/1000000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (319951105921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-319951105921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 62, 57], ⟨147, false, (99243/200000)⟩⟩, ⟨.polynomial 1, [59, 56, 36], ⟨128, true, (339547/1000000)⟩⟩, ⟨.polynomial 2, [88, 76, 85, 84, 26], ⟨25, true, (118779/500000)⟩⟩, ⟨.polynomial 3, [89, 70, 86, 84, 27], ⟨28, true, (55233/500000)⟩⟩, ⟨.polynomial 4, [86, 73, 84, 80, 23], ⟨36, true, (144331/1000000)⟩⟩, ⟨.polynomial 5, [81, 72, 80, 74, 24], ⟨68, true, (184213/1000000)⟩⟩, ⟨.polynomial 6, [72, 56, 71, 59, 10], ⟨234, true, (69049/500000)⟩⟩, ⟨.polynomial 7, [85, 69, 84, 70, 37], ⟨147, true, (29437/200000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (29437/200000)⟩, ⟨234, true, (69049/500000)⟩, ⟨68, true, (184213/1000000)⟩, ⟨36, true, (144331/1000000)⟩, ⟨28, true, (55233/500000)⟩, ⟨25, true, (118779/500000)⟩, ⟨128, true, (339547/1000000)⟩, ⟨147, false, (99243/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 55, 66, 61, 23], ⟨146, true, (9143/50000)⟩⟩, ⟨.polynomial 9, [69, 56, 67, 58, 24], ⟨156, true, (149513/1000000)⟩⟩, ⟨.polynomial 10, [76, 47, 66, 59, 22], ⟨139, true, (721/3125)⟩⟩, ⟨.polynomial 11, [74, 48, 67, 54, 23], ⟨149, true, (123629/1000000)⟩⟩, ⟨.polynomial 12, [89, 69, 84, 74, 11], ⟨27, true, (104579/1000000)⟩⟩, ⟨.polynomial 13, [85, 44, 81, 46, 30], ⟨179, true, (144503/1000000)⟩⟩, ⟨.polynomial 14, [84, 45, 82, 46, 31], ⟨679, true, (19267/200000)⟩⟩, ⟨.polynomial 15, [11, 59, 82, 80, 23], ⟨38, true, (113179/1000000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (113179/1000000)⟩, ⟨679, true, (19267/200000)⟩, ⟨179, true, (144503/1000000)⟩, ⟨27, true, (104579/1000000)⟩, ⟨149, true, (123629/1000000)⟩, ⟨139, true, (721/3125)⟩, ⟨156, true, (149513/1000000)⟩, ⟨146, true, (9143/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 47, 83, 49, 16], ⟨78, true, (148953/1000000)⟩⟩, ⟨.polynomial 17, [83, 93, 64, 14, 75, 99, 38], ⟨236, true, (40419/250000)⟩⟩, ⟨.polynomial 18, [82, 91, 61, 102, 81, 94, 30], ⟨46, true, (6269/50000)⟩⟩, ⟨.polynomial 19, [83, 91, 62, 6, 79, 96, 33], ⟨57, true, (150303/1000000)⟩⟩, ⟨.polynomial 20, [4, 74, 64, 104, 87, 2, 44], ⟨268, true, (181091/1000000)⟩⟩, ⟨.polynomial 21, [97, 10, 90, 70, 95, 68, 46], ⟨569, true, (15761/100000)⟩⟩, ⟨.polynomial 22, [10, 4, 78, 74, 83, 69, 36], ⟨369, true, (160717/1000000)⟩⟩, ⟨.polynomial 23, [7, 57, 67, 96, 90, 70, 47], ⟨168, true, (123039/1000000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (123039/1000000)⟩, ⟨369, true, (160717/1000000)⟩, ⟨569, true, (15761/100000)⟩, ⟨268, true, (181091/1000000)⟩, ⟨57, true, (150303/1000000)⟩, ⟨46, true, (6269/50000)⟩, ⟨236, true, (40419/250000)⟩, ⟨78, true, (148953/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [109, 57, 86, 95, 101, 22, 26], ⟨27, true, (11299/100000)⟩⟩, ⟨.polynomial 25, [89, 59, 68, 79, 88, 3, 37], ⟨469, true, (90049/500000)⟩⟩, ⟨.polynomial 26, [19, 59, 89, 72, 92, 65, 33], ⟨278, true, (14877/125000)⟩⟩, ⟨.polynomial 27, [2, 104, 89], ⟨24, true, (29899/100000)⟩⟩, ⟨.polynomial 28, [23, 101, 75], ⟨13, true, (330331/1000000)⟩⟩, ⟨.polynomial 29, [24, 98, 6], ⟨39, true, (12439/31250)⟩⟩, ⟨.polynomial 30, [11, 103, 21], ⟨14, true, (10031/25000)⟩⟩, ⟨.polynomial 31, [12, 100, 5], ⟨49, true, (199239/500000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (199239/500000)⟩, ⟨14, true, (10031/25000)⟩, ⟨39, true, (12439/31250)⟩, ⟨13, true, (330331/1000000)⟩, ⟨24, true, (29899/100000)⟩, ⟨278, true, (14877/125000)⟩, ⟨469, true, (90049/500000)⟩, ⟨27, true, (11299/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [109, 15, 71], ⟨48, true, (334953/1000000)⟩⟩, ⟨.polynomial 33, [109, 106, 23], ⟨15, true, (335513/1000000)⟩⟩, ⟨.polynomial 34, [110, 103, 12], ⟨59, true, (34361/100000)⟩⟩, ⟨.polynomial 35, [108, 29, 11], ⟨18, true, (100063/250000)⟩⟩, ⟨.polynomial 36, [106, 105, 21], ⟨79, true, (56467/200000)⟩⟩, ⟨.polynomial 37, [19, 95, 84], ⟨123, true, (86919/250000)⟩⟩, ⟨.polynomial 38, [96, 17, 14], ⟨128, true, (39713/100000)⟩⟩, ⟨.polynomial 39, [31, 78, 72], ⟨148, true, (66637/200000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (66637/200000)⟩, ⟨128, true, (39713/100000)⟩, ⟨123, true, (86919/250000)⟩, ⟨79, true, (56467/200000)⟩, ⟨18, true, (100063/250000)⟩, ⟨59, true, (34361/100000)⟩, ⟨15, true, (335513/1000000)⟩, ⟨48, true, (334953/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨148, true, (66637/200000)⟩, ⟨128, true, (39713/100000)⟩, ⟨123, true, (86919/250000)⟩, ⟨79, true, (56467/200000)⟩, ⟨18, true, (100063/250000)⟩, ⟨59, true, (34361/100000)⟩, ⟨15, true, (335513/1000000)⟩, ⟨48, true, (334953/1000000)⟩, ⟨49, true, (199239/500000)⟩, ⟨14, true, (10031/25000)⟩, ⟨39, true, (12439/31250)⟩, ⟨13, true, (330331/1000000)⟩, ⟨24, true, (29899/100000)⟩, ⟨278, true, (14877/125000)⟩, ⟨27, true, (11299/100000)⟩, ⟨369, true, (160717/1000000)⟩, ⟨569, true, (15761/100000)⟩, ⟨57, true, (150303/1000000)⟩, ⟨78, true, (148953/1000000)⟩, ⟨38, true, (113179/1000000)⟩, ⟨179, true, (144503/1000000)⟩, ⟨156, true, (149513/1000000)⟩, ⟨146, true, (9143/50000)⟩, ⟨68, true, (184213/1000000)⟩, ⟨36, true, (144331/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨138, false, (68291855877/125000000000)⟩, ⟨359, false, (705681/1000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨124, false, (173643/200000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨17, false, (72131539407/125000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨35, false, (174823/200000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (20899138293/50000000000)⟩, ⟨249, true, (448478835447/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (9540019577/50000000000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 20, 23, 24, 26, 30, 31, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 109, 113, 115, 116, 117, 119, 122, 123, 124, 126] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [57, 20, 56], ⟨189, true, (330503/1000000)⟩⟩, ⟨.polynomial 41, [6, 54], ⟨259, true, (94351/500000)⟩⟩, ⟨.polynomial 42, [5, 55], ⟨279, true, (38763/250000)⟩⟩, ⟨.polynomial 43, [14, 46], ⟨37, true, (71999/500000)⟩⟩, ⟨.polynomial 44, [6, 38], ⟨239, true, (38047/200000)⟩⟩, ⟨.polynomial 45, [5, 30], ⟨489, true, (67663/500000)⟩⟩, ⟨.polynomial 46, [12], ⟨13, true, (335513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [62, 87, 96, 21, 26, 90, 78], ⟨378, true, (24013/250000)⟩⟩]
def state5 : List Endpoint := [⟨378, true, (24013/250000)⟩, ⟨13, true, (335513/1000000)⟩, ⟨489, true, (67663/500000)⟩, ⟨239, true, (38047/200000)⟩, ⟨37, true, (71999/500000)⟩, ⟨279, true, (38763/250000)⟩, ⟨259, true, (94351/500000)⟩, ⟨189, true, (330503/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [63, 88, 97, 22, 17, 89], ⟨147, true, (41419/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [64, 89, 98, 23, 17, 88], ⟨479, true, (64059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [65, 90, 99, 24, 15, 8, 72], ⟨579, true, (72693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 80, 28, 7, 18, 82, 74], ⟨478, true, (59371/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 80, 98, 36, 30, 4, 69], ⟨678, true, (101497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [63, 81, 99, 37, 97, 79, 12], ⟨689, true, (350279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [60, 35, 100, 102, 26, 96, 95], ⟨246, true, (85849/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [61, 36, 101, 103, 104, 79, 6], ⟨467, true, (51733/500000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (51733/500000)⟩, ⟨246, true, (85849/250000)⟩, ⟨689, true, (350279/1000000)⟩, ⟨678, true, (101497/1000000)⟩, ⟨478, true, (59371/500000)⟩, ⟨579, true, (72693/500000)⟩, ⟨479, true, (64059/500000)⟩, ⟨147, true, (41419/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [60, 32, 101, 104, 107, 26], ⟨36, true, (152007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [61, 33, 102, 105, 68, 47], ⟨356, false, (716287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [56, 8, 15, 98, 101, 89, 84], ⟨378, true, (2273/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [55, 78, 32, 96, 112, 107, 42], ⟨67, true, (1621/15625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [56, 79, 33, 97, 112, 25, 104], ⟨79, true, (337627/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 77, 18, 34, 103, 84, 83], ⟨457, true, (113529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [53, 12, 89, 94, 116, 34, 114], ⟨27, true, (35063/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [54, 13, 90, 95, 25, 104, 98], ⟨127, true, (340431/1000000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (340431/1000000)⟩, ⟨27, true, (35063/250000)⟩, ⟨457, true, (113529/1000000)⟩, ⟨79, true, (337627/1000000)⟩, ⟨67, true, (1621/15625)⟩, ⟨378, true, (2273/20000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨36, true, (152007/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 14, 91, 96, 92, 46, 82], ⟨167, true, (12979/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [51, 82, 84, 86, 116, 18, 44], ⟨37, true, (195419/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [51, 82, 46, 83, 28, 109, 21], ⟨237, true, (18359/125000)⟩⟩, ⟨.polynomial 47, [32, 80], ⟨259, true, (64483/250000)⟩⟩, ⟨.polynomial 48, [112, 81], ⟨289, true, (445981/1000000)⟩⟩, ⟨.polynomial 49, [31, 63], ⟨239, true, (230619/1000000)⟩⟩, ⟨.polynomial 50, [10, 17], ⟨89, true, (712091/1000000)⟩⟩, ⟨.polynomial 51, [15, 6], ⟨124, true, (178537/250000)⟩⟩]
def state8 : List Endpoint := [⟨124, true, (178537/250000)⟩, ⟨89, true, (712091/1000000)⟩, ⟨239, true, (230619/1000000)⟩, ⟨289, true, (445981/1000000)⟩, ⟨259, true, (64483/250000)⟩, ⟨237, true, (18359/125000)⟩, ⟨37, true, (195419/1000000)⟩, ⟨167, true, (12979/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨124, true, (178537/250000)⟩, ⟨89, true, (712091/1000000)⟩, ⟨239, true, (230619/1000000)⟩, ⟨289, true, (445981/1000000)⟩, ⟨259, true, (64483/250000)⟩, ⟨237, true, (18359/125000)⟩, ⟨37, true, (195419/1000000)⟩, ⟨167, true, (12979/125000)⟩, ⟨127, true, (340431/1000000)⟩, ⟨27, true, (35063/250000)⟩, ⟨457, true, (113529/1000000)⟩, ⟨79, true, (337627/1000000)⟩, ⟨67, true, (1621/15625)⟩, ⟨378, true, (2273/20000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨36, true, (152007/1000000)⟩, ⟨246, true, (85849/250000)⟩, ⟨689, true, (350279/1000000)⟩, ⟨478, true, (59371/500000)⟩, ⟨579, true, (72693/500000)⟩, ⟨489, true, (67663/500000)⟩, ⟨189, true, (330503/1000000)⟩, ⟨128, true, (39713/100000)⟩, ⟨123, true, (86919/250000)⟩, ⟨18, true, (100063/250000)⟩, ⟨59, true, (34361/100000)⟩, ⟨369, true, (160717/1000000)⟩, ⟨38, true, (113179/1000000)⟩, ⟨156, true, (149513/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨138, false, (68291855877/125000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨124, false, (173643/200000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨35, false, (174823/200000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (20899138293/50000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (9540019577/50000000000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 26, 31, 33, 34, 36, 37, 47, 51, 53, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 52, [9, 84, 78], ⟨24, true, (81563/250000)⟩⟩, ⟨.polynomial 53, [16, 81, 27], ⟨39, true, (101431/250000)⟩⟩, ⟨.polynomial 54, [83, 14, 9], ⟨17, true, (9393/31250)⟩⟩, ⟨.polynomial 55, [8, 79, 72], ⟨235, true, (41609/125000)⟩⟩, ⟨.polynomial 56, [82, 80, 14], ⟨245, true, (299529/1000000)⟩⟩, ⟨.polynomial 57, [74, 72, 24], ⟨359, true, (165693/500000)⟩⟩, ⟨.polynomial 58, [19, 73, 64], ⟨389, true, (5993/20000)⟩⟩, ⟨.polynomial 2, [96, 32, 94, 93, 58], ⟨25, true, (244877/1000000)⟩⟩]
def state9 : List Endpoint := [⟨25, true, (244877/1000000)⟩, ⟨389, true, (5993/20000)⟩, ⟨359, true, (165693/500000)⟩, ⟨245, true, (299529/1000000)⟩, ⟨235, true, (41609/125000)⟩, ⟨17, true, (9393/31250)⟩, ⟨39, true, (101431/250000)⟩, ⟨24, true, (81563/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [97, 9, 95, 35, 59], ⟨28, true, (953/8000)⟩⟩, ⟨.polynomial 4, [95, 89, 7, 92, 55], ⟨36, true, (153169/1000000)⟩⟩, ⟨.polynomial 5, [93, 11, 92, 90, 56], ⟨68, true, (23369/125000)⟩⟩, ⟨.polynomial 6, [34, 82, 90, 83, 44], ⟨234, true, (149789/1000000)⟩⟩, ⟨.polynomial 8, [12, 80, 87, 84, 55], ⟨146, true, (23233/125000)⟩⟩, ⟨.polynomial 10, [36, 75, 87, 83, 53], ⟨139, true, (238513/1000000)⟩⟩, ⟨.polynomial 12, [98, 22, 11, 92, 70], ⟨147, true, (168897/1000000)⟩⟩, ⟨.polynomial 13, [12, 73, 26, 74, 60], ⟨179, true, (165273/1000000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (165273/1000000)⟩, ⟨147, true, (168897/1000000)⟩, ⟨139, true, (238513/1000000)⟩, ⟨146, true, (23233/125000)⟩, ⟨234, true, (149789/1000000)⟩, ⟨68, true, (23369/125000)⟩, ⟨36, true, (153169/1000000)⟩, ⟨28, true, (953/8000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [7, 9, 17, 95, 52], ⟨38, true, (60481/500000)⟩⟩, ⟨.polynomial 59, [0, 38, 41, 10, 61], ⟨138, true, (11481/62500)⟩⟩, ⟨.polynomial 16, [42, 76, 19, 77, 47], ⟨78, true, (34057/200000)⟩⟩, ⟨.polynomial 60, [44, 39, 20, 83, 68], ⟨589, true, (140061/1000000)⟩⟩, ⟨.polynomial 17, [43, 103, 88, 12, 95, 106, 68], ⟨236, true, (8631/50000)⟩⟩, ⟨.polynomial 18, [16, 102, 87, 109, 21, 104, 61], ⟨46, true, (32499/250000)⟩⟩, ⟨.polynomial 19, [17, 19, 88, 31, 99, 106, 64], ⟨57, true, (84879/500000)⟩⟩, ⟨.polynomial 61, [108, 96, 87, 111, 48, 39, 72], ⟨256, true, (44851/250000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (44851/250000)⟩, ⟨57, true, (84879/500000)⟩, ⟨46, true, (32499/250000)⟩, ⟨236, true, (8631/50000)⟩, ⟨589, true, (140061/1000000)⟩, ⟨78, true, (34057/200000)⟩, ⟨138, true, (11481/62500)⟩, ⟨38, true, (60481/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 21, [107, 10, 104, 94, 49, 92, 76], ⟨569, true, (84019/500000)⟩⟩, ⟨.polynomial 62, [5, 109, 26, 35, 50, 43, 72], ⟨479, true, (154697/1000000)⟩⟩, ⟨.polynomial 63, [49, 44, 8, 104, 105, 11, 64], ⟨347, true, (1469/15625)⟩⟩, ⟨.polynomial 23, [10, 87, 20, 108, 28, 95, 78], ⟨168, true, (128309/1000000)⟩⟩, ⟨.polynomial 24, [27, 87, 106, 52, 112, 50, 59], ⟨27, true, (35363/250000)⟩⟩, ⟨.polynomial 64, [52, 46, 11, 102, 108, 89, 67], ⟨369, true, (187229/1000000)⟩⟩, ⟨.polynomial 26, [18, 89, 30, 43, 53, 48, 65], ⟨278, true, (157077/1000000)⟩⟩, ⟨.polynomial 27, [2, 115, 109], ⟨24, true, (81863/250000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (81863/250000)⟩, ⟨278, true, (157077/1000000)⟩, ⟨369, true, (187229/1000000)⟩, ⟨27, true, (35363/250000)⟩, ⟨168, true, (128309/1000000)⟩, ⟨347, true, (1469/15625)⟩, ⟨479, true, (154697/1000000)⟩, ⟨569, true, (84019/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [22, 113, 100], ⟨13, true, (339169/1000000)⟩⟩, ⟨.polynomial 29, [23, 113, 3], ⟨39, true, (216699/500000)⟩⟩, ⟨.polynomial 30, [12, 115, 21], ⟨14, true, (20443/50000)⟩⟩, ⟨.polynomial 32, [119, 16, 53], ⟨48, true, (382027/1000000)⟩⟩, ⟨.polynomial 34, [119, 116, 11], ⟨59, true, (177019/500000)⟩⟩, ⟨.polynomial 35, [118, 26, 9], ⟨18, true, (408261/1000000)⟩⟩, ⟨.polynomial 37, [17, 113, 106], ⟨123, true, (17931/50000)⟩⟩, ⟨.polynomial 65, [15, 114, 67], ⟨125, true, (421917/1000000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (421917/1000000)⟩, ⟨123, true, (17931/50000)⟩, ⟨18, true, (408261/1000000)⟩, ⟨59, true, (177019/500000)⟩, ⟨48, true, (382027/1000000)⟩, ⟨14, true, (20443/50000)⟩, ⟨39, true, (216699/500000)⟩, ⟨13, true, (339169/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 66, [116, 9, 101], ⟨258, true, (343077/1000000)⟩⟩, ⟨.polynomial 40, [100, 25, 99], ⟨189, true, (351273/1000000)⟩⟩, ⟨.polynomial 67, [6, 99], ⟨248, true, (76219/500000)⟩⟩, ⟨.polynomial 68, [51, 80], ⟨279, true, (186271/1000000)⟩⟩, ⟨.polynomial 69, [38, 76], ⟨589, true, (157607/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [102, 123, 129, 16, 10, 45], ⟨147, true, (42469/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [103, 124, 130, 17, 9, 50, 110], ⟨579, true, (39359/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [102, 120, 127, 135, 133, 43, 41], ⟨356, true, (6048/15625)⟩⟩]
def state14 : List Endpoint := [⟨356, true, (6048/15625)⟩, ⟨579, true, (39359/250000)⟩, ⟨147, true, (42469/250000)⟩, ⟨589, true, (157607/1000000)⟩, ⟨279, true, (186271/1000000)⟩, ⟨248, true, (76219/500000)⟩, ⟨189, true, (351273/1000000)⟩, ⟨258, true, (343077/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨356, true, (6048/15625)⟩, ⟨579, true, (39359/250000)⟩, ⟨147, true, (42469/250000)⟩, ⟨589, true, (157607/1000000)⟩, ⟨279, true, (186271/1000000)⟩, ⟨248, true, (76219/500000)⟩, ⟨189, true, (351273/1000000)⟩, ⟨258, true, (343077/1000000)⟩, ⟨125, true, (421917/1000000)⟩, ⟨123, true, (17931/50000)⟩, ⟨18, true, (408261/1000000)⟩, ⟨59, true, (177019/500000)⟩, ⟨48, true, (382027/1000000)⟩, ⟨14, true, (20443/50000)⟩, ⟨39, true, (216699/500000)⟩, ⟨13, true, (339169/1000000)⟩, ⟨24, true, (81863/250000)⟩, ⟨278, true, (157077/1000000)⟩, ⟨369, true, (187229/1000000)⟩, ⟨168, true, (128309/1000000)⟩, ⟨347, true, (1469/15625)⟩, ⟨479, true, (154697/1000000)⟩, ⟨569, true, (84019/500000)⟩, ⟨256, true, (44851/250000)⟩, ⟨57, true, (84879/500000)⟩, ⟨236, true, (8631/50000)⟩, ⟨78, true, (34057/200000)⟩, ⟨138, true, (11481/62500)⟩, ⟨38, true, (60481/500000)⟩, ⟨179, true, (165273/1000000)⟩, ⟨146, true, (23233/125000)⟩, ⟨68, true, (23369/125000)⟩, ⟨36, true, (153169/1000000)⟩, ⟨28, true, (953/8000)⟩, ⟨389, true, (5993/20000)⟩, ⟨245, true, (299529/1000000)⟩, ⟨124, true, (178537/250000)⟩, ⟨89, true, (712091/1000000)⟩, ⟨239, true, (230619/1000000)⟩, ⟨289, true, (445981/1000000)⟩, ⟨37, true, (195419/1000000)⟩, ⟨457, true, (113529/1000000)⟩, ⟨378, true, (2273/20000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨156, true, (149513/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨124, false, (173643/200000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨35, false, (174823/200000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 35, 37, 38, 39, 41, 43, 48, 49, 50, 51, 54, 58, 61, 62, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [68, 84, 24, 40, 12, 86, 80], ⟨478, true, (99/800)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 84, 96, 33, 27, 43, 75], ⟨678, true, (3347/31250)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [69, 85, 97, 34, 39, 36, 8], ⟨689, true, (371293/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [66, 47, 98, 100, 19, 38, 39], ⟨246, true, (182853/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [67, 48, 99, 101, 102, 45, 6], ⟨467, true, (26757/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 27, 99, 102, 104, 19], ⟨36, true, (157359/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [67, 28, 100, 103, 39, 13, 45], ⟨268, true, (20251/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [65, 90, 97, 32, 15, 92], ⟨156, true, (1501/10000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (1501/10000)⟩, ⟨268, true, (20251/100000)⟩, ⟨36, true, (157359/1000000)⟩, ⟨467, true, (26757/250000)⟩, ⟨246, true, (182853/500000)⟩, ⟨689, true, (371293/1000000)⟩, ⟨678, true, (3347/31250)⟩, ⟨478, true, (99/800)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 29, 12, 100, 101, 94, 42], ⟨378, true, (115943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [63, 85, 26, 100, 110, 106, 40], ⟨67, true, (104067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [64, 86, 27, 101, 110, 21, 47], ⟨79, true, (86237/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [63, 86, 99, 101, 104, 38, 45], ⟨368, true, (152693/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 85, 16, 29, 47, 92, 91], ⟨457, true, (23159/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [62, 34, 95, 33, 115, 29, 113], ⟨27, true, (17991/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 35, 96, 34, 23, 50, 103], ⟨127, true, (17371/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 36, 97, 35, 98, 45, 90], ⟨167, true, (52097/500000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (52097/500000)⟩, ⟨127, true, (17371/50000)⟩, ⟨27, true, (17991/125000)⟩, ⟨457, true, (23159/200000)⟩, ⟨368, true, (152693/1000000)⟩, ⟨79, true, (86237/250000)⟩, ⟨67, true, (104067/1000000)⟩, ⟨378, true, (115943/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [62, 90, 92, 94, 16, 99, 4], ⟨367, true, (72823/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [62, 90, 46, 91, 32, 45, 31], ⟨37, true, (50549/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [63, 91, 47, 92, 27, 111, 56], ⟨237, true, (15473/100000)⟩⟩, ⟨.polynomial 47, [30, 89], ⟨259, true, (265759/1000000)⟩⟩, ⟨.polynomial 48, [57, 90], ⟨289, true, (457607/1000000)⟩⟩, ⟨.polynomial 70, [57, 73], ⟨249, true, (114447/250000)⟩⟩, ⟨.polynomial 50, [12, 20], ⟨89, true, (718021/1000000)⟩⟩, ⟨.polynomial 51, [18, 7], ⟨124, true, (89759/125000)⟩⟩]
def state17 : List Endpoint := [⟨124, true, (89759/125000)⟩, ⟨89, true, (718021/1000000)⟩, ⟨249, true, (114447/250000)⟩, ⟨289, true, (457607/1000000)⟩, ⟨259, true, (265759/1000000)⟩, ⟨237, true, (15473/100000)⟩, ⟨37, true, (50549/250000)⟩, ⟨367, true, (72823/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨124, true, (89759/125000)⟩, ⟨89, true, (718021/1000000)⟩, ⟨249, true, (114447/250000)⟩, ⟨289, true, (457607/1000000)⟩, ⟨259, true, (265759/1000000)⟩, ⟨237, true, (15473/100000)⟩, ⟨37, true, (50549/250000)⟩, ⟨367, true, (72823/500000)⟩, ⟨167, true, (52097/500000)⟩, ⟨127, true, (17371/50000)⟩, ⟨27, true, (17991/125000)⟩, ⟨457, true, (23159/200000)⟩, ⟨79, true, (86237/250000)⟩, ⟨67, true, (104067/1000000)⟩, ⟨378, true, (115943/1000000)⟩, ⟨156, true, (1501/10000)⟩, ⟨268, true, (20251/100000)⟩, ⟨36, true, (157359/1000000)⟩, ⟨467, true, (26757/250000)⟩, ⟨246, true, (182853/500000)⟩, ⟨689, true, (371293/1000000)⟩, ⟨678, true, (3347/31250)⟩, ⟨478, true, (99/800)⟩, ⟨579, true, (39359/250000)⟩, ⟨589, true, (157607/1000000)⟩, ⟨248, true, (76219/500000)⟩, ⟨189, true, (351273/1000000)⟩, ⟨123, true, (17931/50000)⟩, ⟨18, true, (408261/1000000)⟩, ⟨59, true, (177019/500000)⟩, ⟨14, true, (20443/50000)⟩, ⟨369, true, (187229/1000000)⟩, ⟨168, true, (128309/1000000)⟩, ⟨256, true, (44851/250000)⟩, ⟨38, true, (60481/500000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨124, false, (173643/200000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 30, 33, 34, 35, 37, 42, 43, 47, 52, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [10, 87, 81], ⟨24, true, (41241/125000)⟩⟩, ⟨.polynomial 53, [18, 84, 32], ⟨39, true, (109397/250000)⟩⟩, ⟨.polynomial 54, [86, 15, 10], ⟨17, true, (301261/1000000)⟩⟩, ⟨.polynomial 55, [8, 83, 76], ⟨235, true, (34073/100000)⟩⟩, ⟨.polynomial 56, [85, 84, 15], ⟨245, true, (60359/200000)⟩⟩, ⟨.polynomial 71, [38, 84, 20], ⟨125, true, (52813/125000)⟩⟩, ⟨.polynomial 1, [85, 22, 38], ⟨128, true, (423819/1000000)⟩⟩, ⟨.polynomial 57, [80, 78, 30], ⟨359, true, (85859/250000)⟩⟩]
def state18 : List Endpoint := [⟨359, true, (85859/250000)⟩, ⟨128, true, (423819/1000000)⟩, ⟨125, true, (52813/125000)⟩, ⟨245, true, (60359/200000)⟩, ⟨235, true, (34073/100000)⟩, ⟨17, true, (301261/1000000)⟩, ⟨39, true, (109397/250000)⟩, ⟨24, true, (41241/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [22, 79, 71], ⟨389, true, (301943/1000000)⟩⟩, ⟨.polynomial 72, [27, 31, 30], ⟨468, true, (168941/500000)⟩⟩, ⟨.polynomial 2, [101, 39, 99, 98, 67], ⟨25, true, (123029/500000)⟩⟩, ⟨.polynomial 3, [102, 12, 100, 45, 68], ⟨28, true, (122441/1000000)⟩⟩, ⟨.polynomial 4, [100, 95, 10, 98, 64], ⟨36, true, (157993/1000000)⟩⟩, ⟨.polynomial 5, [99, 14, 98, 96, 65], ⟨68, true, (3757/20000)⟩⟩, ⟨.polynomial 73, [41, 39, 96, 14, 58], ⟨234, true, (154143/1000000)⟩⟩, ⟨.polynomial 74, [42, 18, 97, 93, 59], ⟨239, true, (241219/1000000)⟩⟩]
def state19 : List Endpoint := [⟨239, true, (241219/1000000)⟩, ⟨234, true, (154143/1000000)⟩, ⟨68, true, (3757/20000)⟩, ⟨36, true, (157993/1000000)⟩, ⟨28, true, (122441/1000000)⟩, ⟨25, true, (123029/500000)⟩, ⟨468, true, (168941/500000)⟩, ⟨389, true, (301943/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 75, [15, 86, 46, 11, 64], ⟨45, true, (961/5000)⟩⟩, ⟨.polynomial 8, [17, 89, 96, 93, 66], ⟨146, true, (3729/20000)⟩⟩, ⟨.polynomial 9, [12, 90, 97, 92, 67], ⟨156, true, (150187/1000000)⟩⟩, ⟨.polynomial 10, [46, 85, 97, 93, 65], ⟨139, true, (47951/200000)⟩⟩, ⟨.polynomial 11, [20, 86, 98, 90, 66], ⟨149, true, (126361/1000000)⟩⟩, ⟨.polynomial 12, [108, 30, 18, 102, 82], ⟨147, true, (170919/1000000)⟩⟩, ⟨.polynomial 13, [19, 85, 34, 86, 73], ⟨179, true, (167347/1000000)⟩⟩, ⟨.polynomial 15, [11, 14, 24, 105, 65], ⟨38, true, (123129/1000000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (123129/1000000)⟩, ⟨179, true, (167347/1000000)⟩, ⟨147, true, (170919/1000000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨139, true, (47951/200000)⟩, ⟨156, true, (150187/1000000)⟩, ⟨146, true, (3729/20000)⟩, ⟨45, true, (961/5000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [0, 50, 52, 15, 74], ⟨138, true, (23911/125000)⟩⟩, ⟨.polynomial 16, [53, 88, 26, 89, 61], ⟨78, true, (172419/1000000)⟩⟩, ⟨.polynomial 17, [53, 112, 98, 15, 105, 114, 80], ⟨236, true, (174367/1000000)⟩⟩, ⟨.polynomial 18, [22, 111, 97, 117, 27, 113, 73], ⟨46, true, (130699/1000000)⟩⟩, ⟨.polynomial 61, [11, 105, 96, 118, 57, 47, 83], ⟨256, true, (193829/1000000)⟩⟩, ⟨.polynomial 21, [115, 9, 112, 103, 58, 101, 87], ⟨569, true, (169719/1000000)⟩⟩, ⟨.polynomial 62, [54, 117, 31, 41, 59, 52, 83], ⟨479, true, (162673/1000000)⟩⟩, ⟨.polynomial 63, [58, 53, 6, 112, 113, 9, 75], ⟨347, true, (2477/25000)⟩⟩]
def state21 : List Endpoint := [⟨347, true, (2477/25000)⟩, ⟨479, true, (162673/1000000)⟩, ⟨569, true, (169719/1000000)⟩, ⟨256, true, (193829/1000000)⟩, ⟨46, true, (130699/1000000)⟩, ⟨236, true, (174367/1000000)⟩, ⟨78, true, (172419/1000000)⟩, ⟨138, true, (23911/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 23, [8, 97, 23, 116, 33, 104, 89], ⟨168, true, (64743/500000)⟩⟩, ⟨.polynomial 24, [32, 97, 114, 61, 120, 26, 71], ⟨27, true, (146283/1000000)⟩⟩, ⟨.polynomial 64, [61, 54, 9, 111, 116, 99, 78], ⟨369, true, (50639/250000)⟩⟩, ⟨.polynomial 76, [18, 98, 103, 9, 64, 57, 90], ⟨578, true, (9657/100000)⟩⟩, ⟨.polynomial 26, [21, 100, 36, 50, 63, 58, 77], ⟨278, true, (163519/1000000)⟩⟩, ⟨.polynomial 27, [3, 124, 118], ⟨24, true, (332283/1000000)⟩⟩, ⟨.polynomial 28, [25, 122, 110], ⟨13, true, (343993/1000000)⟩⟩, ⟨.polynomial 29, [26, 122, 4], ⟨39, true, (453549/1000000)⟩⟩]
def state22 : List Endpoint := [⟨39, true, (453549/1000000)⟩, ⟨13, true, (343993/1000000)⟩, ⟨24, true, (332283/1000000)⟩, ⟨278, true, (163519/1000000)⟩, ⟨578, true, (9657/100000)⟩, ⟨369, true, (50639/250000)⟩, ⟨27, true, (146283/1000000)⟩, ⟨168, true, (64743/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨39, true, (453549/1000000)⟩, ⟨13, true, (343993/1000000)⟩, ⟨24, true, (332283/1000000)⟩, ⟨278, true, (163519/1000000)⟩, ⟨578, true, (9657/100000)⟩, ⟨369, true, (50639/250000)⟩, ⟨27, true, (146283/1000000)⟩, ⟨168, true, (64743/500000)⟩, ⟨347, true, (2477/25000)⟩, ⟨479, true, (162673/1000000)⟩, ⟨569, true, (169719/1000000)⟩, ⟨256, true, (193829/1000000)⟩, ⟨46, true, (130699/1000000)⟩, ⟨236, true, (174367/1000000)⟩, ⟨78, true, (172419/1000000)⟩, ⟨138, true, (23911/125000)⟩, ⟨38, true, (123129/1000000)⟩, ⟨179, true, (167347/1000000)⟩, ⟨147, true, (170919/1000000)⟩, ⟨149, true, (126361/1000000)⟩, ⟨156, true, (150187/1000000)⟩, ⟨146, true, (3729/20000)⟩, ⟨45, true, (961/5000)⟩, ⟨239, true, (241219/1000000)⟩, ⟨68, true, (3757/20000)⟩, ⟨36, true, (157993/1000000)⟩, ⟨28, true, (122441/1000000)⟩, ⟨468, true, (168941/500000)⟩, ⟨389, true, (301943/1000000)⟩, ⟨359, true, (85859/250000)⟩, ⟨245, true, (60359/200000)⟩, ⟨235, true, (34073/100000)⟩, ⟨124, true, (89759/125000)⟩, ⟨89, true, (718021/1000000)⟩, ⟨249, true, (114447/250000)⟩, ⟨289, true, (457607/1000000)⟩, ⟨259, true, (265759/1000000)⟩, ⟨37, true, (50549/250000)⟩, ⟨367, true, (72823/500000)⟩, ⟨127, true, (17371/50000)⟩, ⟨457, true, (23159/200000)⟩, ⟨378, true, (115943/1000000)⟩, ⟨478, true, (99/800)⟩, ⟨356, false, (716287/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 35, 36, 40, 41, 42, 43, 44, 46, 47, 49, 51, 54, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 32, [94, 14, 42], ⟨48, true, (389169/1000000)⟩⟩, ⟨.polynomial 34, [94, 91, 11], ⟨59, true, (355719/1000000)⟩⟩, ⟨.polynomial 35, [93, 26, 9], ⟨18, true, (12823/31250)⟩⟩, ⟨.polynomial 37, [16, 89, 82], ⟨123, true, (360367/1000000)⟩⟩, ⟨.polynomial 65, [15, 90, 24], ⟨125, true, (54627/125000)⟩⟩, ⟨.polynomial 66, [92, 8, 9], ⟨258, true, (353089/1000000)⟩⟩, ⟨.polynomial 77, [14, 84, 15], ⟨349, true, (354753/1000000)⟩⟩, ⟨.polynomial 40, [78, 24, 77], ⟨189, true, (353347/1000000)⟩⟩]
def state23 : List Endpoint := [⟨189, true, (353347/1000000)⟩, ⟨349, true, (354753/1000000)⟩, ⟨258, true, (353089/1000000)⟩, ⟨125, true, (54627/125000)⟩, ⟨123, true, (360367/1000000)⟩, ⟨18, true, (12823/31250)⟩, ⟨59, true, (355719/1000000)⟩, ⟨48, true, (389169/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 67, [7, 77], ⟨248, true, (19411/125000)⟩⟩, ⟨.polynomial 68, [48, 60], ⟨279, true, (38019/200000)⟩⟩, ⟨.polynomial 69, [39, 57], ⟨589, true, (81669/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [80, 99, 105, 17, 9, 47, 86], ⟨579, true, (79437/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 96, 102, 109, 107, 43, 41], ⟨356, true, (394777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [80, 97, 103, 110, 35, 43, 88], ⟨456, true, (155107/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [80, 22, 108, 51, 107, 1, 0], ⟨567, true, (143201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [80, 94, 106, 40, 29, 56, 86], ⟨678, true, (53871/500000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (53871/500000)⟩, ⟨567, true, (143201/1000000)⟩, ⟨456, true, (155107/1000000)⟩, ⟨356, true, (394777/1000000)⟩, ⟨579, true, (79437/500000)⟩, ⟨589, true, (81669/500000)⟩, ⟨279, true, (38019/200000)⟩, ⟨248, true, (19411/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [81, 95, 107, 41, 49, 44, 8], ⟨689, true, (187221/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [78, 37, 108, 110, 19, 47, 49], ⟨246, true, (368837/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [79, 38, 109, 111, 112, 58, 36], ⟨467, true, (6719/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [78, 29, 109, 112, 114, 19], ⟨36, true, (160409/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [79, 30, 110, 113, 46, 14, 55], ⟨268, true, (104049/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [78, 4, 111, 45, 19, 10], ⟨569, true, (85227/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [78, 101, 108, 35, 56, 15, 41], ⟨469, true, (2623/12500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [79, 102, 109, 36, 18, 104], ⟨156, true, (152351/1000000)⟩⟩]
def state25 : List Endpoint := [⟨156, true, (152351/1000000)⟩, ⟨469, true, (2623/12500)⟩, ⟨569, true, (85227/500000)⟩, ⟨268, true, (104049/500000)⟩, ⟨36, true, (160409/1000000)⟩, ⟨467, true, (6719/62500)⟩, ⟨246, true, (368837/1000000)⟩, ⟨689, true, (187221/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [79, 33, 14, 112, 113, 106, 52], ⟨378, true, (58099/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [78, 29, 28, 112, 122, 118, 49], ⟨67, true, (104173/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [79, 30, 29, 113, 122, 24, 59], ⟨79, true, (346607/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [78, 99, 111, 113, 116, 42, 55], ⟨368, true, (77339/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [78, 98, 18, 31, 58, 104, 103], ⟨457, true, (23209/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [77, 38, 107, 37, 25, 61, 114], ⟨127, true, (87271/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [78, 39, 108, 38, 109, 51, 102], ⟨167, true, (13033/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [74, 16, 69, 111, 113, 107, 58], ⟨478, true, (62397/500000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (62397/500000)⟩, ⟨167, true, (13033/125000)⟩, ⟨127, true, (87271/250000)⟩, ⟨457, true, (23209/200000)⟩, ⟨368, true, (77339/500000)⟩, ⟨79, true, (346607/1000000)⟩, ⟨67, true, (104173/1000000)⟩, ⟨378, true, (58099/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨478, true, (62397/500000)⟩, ⟨167, true, (13033/125000)⟩, ⟨127, true, (87271/250000)⟩, ⟨457, true, (23209/200000)⟩, ⟨368, true, (77339/500000)⟩, ⟨79, true, (346607/1000000)⟩, ⟨67, true, (104173/1000000)⟩, ⟨378, true, (58099/500000)⟩, ⟨156, true, (152351/1000000)⟩, ⟨469, true, (2623/12500)⟩, ⟨569, true, (85227/500000)⟩, ⟨268, true, (104049/500000)⟩, ⟨36, true, (160409/1000000)⟩, ⟨467, true, (6719/62500)⟩, ⟨246, true, (368837/1000000)⟩, ⟨689, true, (187221/500000)⟩, ⟨678, true, (53871/500000)⟩, ⟨356, true, (394777/1000000)⟩, ⟨579, true, (79437/500000)⟩, ⟨589, true, (81669/500000)⟩, ⟨248, true, (19411/125000)⟩, ⟨189, true, (353347/1000000)⟩, ⟨123, true, (360367/1000000)⟩, ⟨18, true, (12823/31250)⟩, ⟨59, true, (355719/1000000)⟩, ⟨39, true, (453549/1000000)⟩, ⟨13, true, (343993/1000000)⟩, ⟨24, true, (332283/1000000)⟩, ⟨578, true, (9657/100000)⟩, ⟨369, true, (50639/250000)⟩, ⟨168, true, (64743/500000)⟩, ⟨256, true, (193829/1000000)⟩, ⟨46, true, (130699/1000000)⟩, ⟨38, true, (123129/1000000)⟩, ⟨179, true, (167347/1000000)⟩, ⟨239, true, (241219/1000000)⟩, ⟨124, true, (89759/125000)⟩, ⟨89, true, (718021/1000000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 28, 29, 30, 32, 33, 34, 36, 37, 39, 43, 44, 48, 49, 55, 64, 65, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [40, 66, 28, 69, 17, 74, 4], ⟨367, true, (73579/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [40, 66, 35, 67, 27, 34, 26], ⟨37, true, (207523/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [41, 67, 36, 68, 24, 86, 37], ⟨237, true, (7831/50000)⟩⟩, ⟨.polynomial 47, [27, 65], ⟨259, true, (267021/1000000)⟩⟩, ⟨.polynomial 48, [41, 66], ⟨289, true, (230709/500000)⟩⟩, ⟨.polynomial 70, [41, 51], ⟨249, true, (28769/62500)⟩⟩, ⟨.polynomial 50, [12, 22], ⟨89, true, (143753/200000)⟩⟩, ⟨.polynomial 51, [20, 8], ⟨124, true, (359309/500000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (359309/500000)⟩, ⟨89, true, (143753/200000)⟩, ⟨249, true, (28769/62500)⟩, ⟨289, true, (230709/500000)⟩, ⟨259, true, (267021/1000000)⟩, ⟨237, true, (7831/50000)⟩, ⟨37, true, (207523/1000000)⟩, ⟨367, true, (73579/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 53, [20, 93, 37], ⟨39, true, (91193/200000)⟩⟩, ⟨.polynomial 78, [41, 94, 18], ⟨49, true, (433539/1000000)⟩⟩, ⟨.polynomial 79, [98, 95, 20], ⟨59, true, (178227/500000)⟩⟩, ⟨.polynomial 54, [97, 17, 12], ⟨17, true, (301437/1000000)⟩⟩, ⟨.polynomial 55, [9, 94, 87], ⟨235, true, (17131/50000)⟩⟩, ⟨.polynomial 56, [96, 95, 16], ⟨245, true, (60409/200000)⟩⟩, ⟨.polynomial 71, [45, 95, 22], ⟨125, true, (21959/50000)⟩⟩, ⟨.polynomial 1, [96, 26, 45], ⟨128, true, (53823/125000)⟩⟩]
def state28 : List Endpoint := [⟨128, true, (53823/125000)⟩, ⟨125, true, (21959/50000)⟩, ⟨245, true, (60409/200000)⟩, ⟨235, true, (17131/50000)⟩, ⟨17, true, (301437/1000000)⟩, ⟨59, true, (178227/500000)⟩, ⟨49, true, (433539/1000000)⟩, ⟨39, true, (91193/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 57, [91, 89, 34], ⟨359, true, (172437/500000)⟩⟩, ⟨.polynomial 58, [24, 90, 82], ⟨389, true, (151099/500000)⟩⟩, ⟨.polynomial 72, [31, 18, 34], ⟨468, true, (8501/25000)⟩⟩, ⟨.polynomial 2, [112, 8, 110, 109, 78], ⟨25, true, (61583/250000)⟩⟩, ⟨.polynomial 3, [113, 13, 111, 53, 79], ⟨28, true, (61631/500000)⟩⟩, ⟨.polynomial 4, [111, 106, 12, 109, 75], ⟨36, true, (6431/40000)⟩⟩, ⟨.polynomial 5, [110, 15, 109, 107, 76], ⟨68, true, (93981/500000)⟩⟩, ⟨.polynomial 73, [45, 43, 107, 15, 70], ⟨234, true, (155849/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (155849/1000000)⟩, ⟨68, true, (93981/500000)⟩, ⟨36, true, (6431/40000)⟩, ⟨28, true, (61631/500000)⟩, ⟨25, true, (61583/250000)⟩, ⟨468, true, (8501/25000)⟩, ⟨389, true, (151099/500000)⟩, ⟨359, true, (172437/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 74, [46, 19, 108, 104, 71], ⟨239, true, (30497/125000)⟩⟩, ⟨.polynomial 80, [52, 95, 15, 11, 75], ⟨45, true, (193221/1000000)⟩⟩, ⟨.polynomial 8, [18, 100, 107, 104, 77], ⟨146, true, (186531/1000000)⟩⟩, ⟨.polynomial 9, [12, 101, 108, 103, 78], ⟨156, true, (76337/500000)⟩⟩, ⟨.polynomial 11, [20, 96, 108, 100, 77], ⟨149, true, (126423/1000000)⟩⟩, ⟨.polynomial 12, [118, 31, 17, 112, 92], ⟨147, true, (42851/250000)⟩⟩, ⟨.polynomial 13, [18, 95, 35, 96, 83], ⟨179, true, (83911/500000)⟩⟩, ⟨.polynomial 15, [10, 13, 24, 115, 76], ⟨38, true, (123543/1000000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (123543/1000000)⟩, ⟨179, true, (83911/500000)⟩, ⟨147, true, (42851/250000)⟩, ⟨149, true, (126423/1000000)⟩, ⟨156, true, (76337/500000)⟩, ⟨146, true, (186531/1000000)⟩, ⟨45, true, (193221/1000000)⟩, ⟨239, true, (30497/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨38, true, (123543/1000000)⟩, ⟨179, true, (83911/500000)⟩, ⟨147, true, (42851/250000)⟩, ⟨149, true, (126423/1000000)⟩, ⟨156, true, (76337/500000)⟩, ⟨146, true, (186531/1000000)⟩, ⟨45, true, (193221/1000000)⟩, ⟨239, true, (30497/125000)⟩, ⟨234, true, (155849/1000000)⟩, ⟨68, true, (93981/500000)⟩, ⟨36, true, (6431/40000)⟩, ⟨28, true, (61631/500000)⟩, ⟨25, true, (61583/250000)⟩, ⟨468, true, (8501/25000)⟩, ⟨389, true, (151099/500000)⟩, ⟨359, true, (172437/500000)⟩, ⟨128, true, (53823/125000)⟩, ⟨245, true, (60409/200000)⟩, ⟨235, true, (17131/50000)⟩, ⟨59, true, (178227/500000)⟩, ⟨124, true, (359309/500000)⟩, ⟨89, true, (143753/200000)⟩, ⟨249, true, (28769/62500)⟩, ⟨289, true, (230709/500000)⟩, ⟨259, true, (267021/1000000)⟩, ⟨37, true, (207523/1000000)⟩, ⟨367, true, (73579/500000)⟩, ⟨478, true, (62397/500000)⟩, ⟨127, true, (87271/250000)⟩, ⟨457, true, (23209/200000)⟩, ⟨378, true, (58099/500000)⟩, ⟨246, true, (368837/1000000)⟩, ⟨689, true, (187221/500000)⟩, ⟨589, true, (81669/500000)⟩, ⟨189, true, (353347/1000000)⟩, ⟨123, true, (360367/1000000)⟩, ⟨18, true, (12823/31250)⟩, ⟨24, true, (332283/1000000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨148, false, (591/800)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨125, false, (163893305597/200000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨24, false, (38424777159/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26357/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 24, 25, 26, 27, 28, 30, 31, 32, 34, 35, 39, 46, 47, 51, 53, 54, 55, 59, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [36, 65, 21, 66, 39], ⟨78, true, (3457/20000)⟩⟩, ⟨.polynomial 81, [84, 35, 17, 15, 46], ⟨138, true, (96717/500000)⟩⟩, ⟨.polynomial 82, [21, 34, 86, 35, 54], ⟨569, true, (17077/100000)⟩⟩, ⟨.polynomial 17, [38, 90, 76, 15, 83, 92, 59], ⟨236, true, (87329/500000)⟩⟩, ⟨.polynomial 18, [21, 89, 75, 95, 24, 91, 53], ⟨46, true, (130789/1000000)⟩⟩, ⟨.polynomial 61, [11, 83, 74, 96, 24, 36, 62], ⟨256, true, (12277/62500)⟩⟩, ⟨.polynomial 62, [39, 94, 27, 35, 25, 33, 61], ⟨479, true, (82181/500000)⟩⟩, ⟨.polynomial 63, [42, 34, 5, 89, 90, 9, 54], ⟨347, true, (50071/500000)⟩⟩]
def state31 : List Endpoint := [⟨347, true, (50071/500000)⟩, ⟨479, true, (82181/500000)⟩, ⟨256, true, (12277/62500)⟩, ⟨46, true, (130789/1000000)⟩, ⟨236, true, (87329/500000)⟩, ⟨569, true, (17077/100000)⟩, ⟨138, true, (96717/500000)⟩, ⟨78, true, (3457/20000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 23, [8, 75, 22, 93, 29, 81, 67], ⟨168, true, (64823/500000)⟩⟩, ⟨.polynomial 24, [46, 75, 91, 45, 97, 25, 50], ⟨27, true, (36923/250000)⟩⟩, ⟨.polynomial 64, [45, 42, 8, 88, 93, 77, 57], ⟨369, true, (205073/1000000)⟩⟩, ⟨.polynomial 76, [17, 76, 80, 10, 30, 38, 68], ⟨578, true, (24393/250000)⟩⟩, ⟨.polynomial 26, [20, 78, 32, 42, 47, 39, 56], ⟨278, true, (41167/250000)⟩⟩, ⟨.polynomial 27, [3, 101, 95], ⟨24, true, (83423/250000)⟩⟩, ⟨.polynomial 28, [24, 99, 87], ⟨13, true, (13871/40000)⟩⟩, ⟨.polynomial 29, [25, 99, 4], ⟨39, true, (14339/31250)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (14339/31250)⟩, ⟨13, true, (13871/40000)⟩, ⟨24, true, (83423/250000)⟩, ⟨278, true, (41167/250000)⟩, ⟨578, true, (24393/250000)⟩, ⟨369, true, (205073/1000000)⟩, ⟨27, true, (36923/250000)⟩, ⟨168, true, (64823/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 32, [104, 15, 43], ⟨48, true, (97661/250000)⟩⟩, ⟨.polynomial 34, [104, 101, 14], ⟨59, true, (35677/100000)⟩⟩, ⟨.polynomial 35, [103, 27, 9], ⟨18, true, (25663/62500)⟩⟩, ⟨.polynomial 37, [15, 99, 92], ⟨123, true, (180329/500000)⟩⟩, ⟨.polynomial 65, [14, 100, 24], ⟨125, true, (221053/500000)⟩⟩, ⟨.polynomial 66, [102, 8, 9], ⟨258, true, (8881/25000)⟩⟩, ⟨.polynomial 77, [14, 94, 15], ⟨349, true, (5586/15625)⟩⟩, ⟨.polynomial 40, [89, 24, 88], ⟨189, true, (176911/500000)⟩⟩]
def state33 : List Endpoint := [⟨189, true, (176911/500000)⟩, ⟨349, true, (5586/15625)⟩, ⟨258, true, (8881/25000)⟩, ⟨125, true, (221053/500000)⟩, ⟨123, true, (180329/500000)⟩, ⟨18, true, (25663/62500)⟩, ⟨59, true, (35677/100000)⟩, ⟨48, true, (97661/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 67, [7, 88], ⟨248, true, (155877/1000000)⟩⟩, ⟨.polynomial 68, [53, 71], ⟨279, true, (95503/500000)⟩⟩, ⟨.polynomial 69, [41, 68], ⟨589, true, (82011/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [91, 109, 115, 17, 9, 51, 96], ⟨579, true, (19903/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [90, 106, 112, 119, 117, 46, 43], ⟨356, true, (79239/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [91, 107, 113, 120, 35, 46, 98], ⟨456, true, (155363/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [91, 22, 118, 55, 117, 1, 0], ⟨567, true, (71919/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [91, 104, 116, 41, 30, 61, 97], ⟨678, true, (337/3125)⟩⟩]
def state34 : List Endpoint := [⟨678, true, (337/3125)⟩, ⟨567, true, (71919/500000)⟩, ⟨456, true, (155363/1000000)⟩, ⟨356, true, (79239/200000)⟩, ⟨579, true, (19903/125000)⟩, ⟨589, true, (82011/500000)⟩, ⟨279, true, (95503/500000)⟩, ⟨248, true, (155877/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [92, 105, 117, 42, 53, 46, 8], ⟨689, true, (93761/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [89, 37, 118, 120, 121, 62, 35], ⟨467, true, (10761/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [88, 31, 118, 121, 123, 18], ⟨36, true, (161211/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [89, 32, 119, 122, 46, 13, 58], ⟨268, true, (209573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [88, 3, 120, 45, 18, 9], ⟨569, true, (85613/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 110, 117, 33, 59, 14, 40], ⟨469, true, (210669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [89, 111, 118, 34, 17, 113], ⟨156, true, (15311/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 32, 13, 121, 122, 115, 53], ⟨378, true, (58113/500000)⟩⟩]
def state35 : List Endpoint := [⟨378, true, (58113/500000)⟩, ⟨156, true, (15311/100000)⟩, ⟨469, true, (210669/1000000)⟩, ⟨569, true, (85613/500000)⟩, ⟨268, true, (209573/1000000)⟩, ⟨36, true, (161211/1000000)⟩, ⟨467, true, (10761/100000)⟩, ⟨689, true, (93761/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨378, true, (58113/500000)⟩, ⟨156, true, (15311/100000)⟩, ⟨469, true, (210669/1000000)⟩, ⟨569, true, (85613/500000)⟩, ⟨268, true, (209573/1000000)⟩, ⟨36, true, (161211/1000000)⟩, ⟨467, true, (10761/100000)⟩, ⟨689, true, (93761/250000)⟩, ⟨678, true, (337/3125)⟩, ⟨567, true, (71919/500000)⟩, ⟨356, true, (79239/200000)⟩, ⟨579, true, (19903/125000)⟩, ⟨589, true, (82011/500000)⟩, ⟨279, true, (95503/500000)⟩, ⟨248, true, (155877/1000000)⟩, ⟨189, true, (176911/500000)⟩, ⟨123, true, (180329/500000)⟩, ⟨18, true, (25663/62500)⟩, ⟨59, true, (35677/100000)⟩, ⟨39, true, (14339/31250)⟩, ⟨13, true, (13871/40000)⟩, ⟨24, true, (83423/250000)⟩, ⟨278, true, (41167/250000)⟩, ⟨578, true, (24393/250000)⟩, ⟨369, true, (205073/1000000)⟩, ⟨168, true, (64823/500000)⟩, ⟨347, true, (50071/500000)⟩, ⟨479, true, (82181/500000)⟩, ⟨256, true, (12277/62500)⟩, ⟨46, true, (130789/1000000)⟩, ⟨138, true, (96717/500000)⟩, ⟨38, true, (123543/1000000)⟩, ⟨179, true, (83911/500000)⟩, ⟨146, true, (186531/1000000)⟩, ⟨239, true, (30497/125000)⟩, ⟨68, true, (93981/500000)⟩, ⟨468, true, (8501/25000)⟩, ⟨389, true, (151099/500000)⟩, ⟨245, true, (60409/200000)⟩, ⟨124, true, (359309/500000)⟩, ⟨89, true, (143753/200000)⟩, ⟨367, true, (73579/500000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨158, false, (80877758139/100000000000)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (255146499857/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 40, 41, 45, 47, 49, 53, 54, 57, 60, 61, 66, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [51, 23, 22, 81, 91, 87, 35], ⟨67, true, (52093/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [52, 24, 23, 82, 91, 19, 41], ⟨79, true, (173513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [51, 70, 80, 82, 85, 32, 39], ⟨368, true, (3879/25000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 69, 16, 25, 41, 74, 73], ⟨457, true, (116073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [50, 31, 76, 30, 20, 43, 83], ⟨127, true, (34939/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [51, 32, 77, 31, 78, 38, 73], ⟨167, true, (52137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [48, 15, 47, 80, 82, 77, 42], ⟨478, true, (62537/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [51, 74, 30, 76, 17, 80, 4], ⟨367, true, (147473/1000000)⟩⟩]
def state36 : List Endpoint := [⟨367, true, (147473/1000000)⟩, ⟨478, true, (62537/500000)⟩, ⟨167, true, (52137/500000)⟩, ⟨127, true, (34939/100000)⟩, ⟨457, true, (116073/1000000)⟩, ⟨368, true, (3879/25000)⟩, ⟨79, true, (173513/500000)⟩, ⟨67, true, (52093/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(1,8,9), 7, 0,3, false⟩, [51, 74, 40, 75, 28, 39, 27], ⟨37, true, (209047/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [52, 75, 41, 76, 25, 92, 43], ⟨237, true, (157087/1000000)⟩⟩, ⟨.polynomial 48, [50, 74], ⟨289, true, (57737/125000)⟩⟩, ⟨.polynomial 50, [10, 19], ⟨89, true, (179719/250000)⟩⟩, ⟨.polynomial 51, [18, 6], ⟨124, true, (359367/500000)⟩⟩, ⟨.polynomial 53, [18, 97, 37], ⟨39, true, (114821/250000)⟩⟩, ⟨.polynomial 78, [43, 98, 16], ⟨49, true, (217229/500000)⟩⟩, ⟨.polynomial 79, [102, 99, 18], ⟨59, true, (178613/500000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (178613/500000)⟩, ⟨49, true, (217229/500000)⟩, ⟨39, true, (114821/250000)⟩, ⟨124, true, (359367/500000)⟩, ⟨89, true, (179719/250000)⟩, ⟨289, true, (57737/125000)⟩, ⟨237, true, (157087/1000000)⟩, ⟨37, true, (209047/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 54, [101, 15, 10], ⟨17, true, (15073/50000)⟩⟩, ⟨.polynomial 55, [7, 98, 91], ⟨235, true, (343087/1000000)⟩⟩, ⟨.polynomial 56, [100, 99, 14], ⟨245, true, (302073/1000000)⟩⟩, ⟨.polynomial 71, [47, 99, 20], ⟨125, true, (221271/500000)⟩⟩, ⟨.polynomial 1, [100, 24, 45], ⟨128, true, (432219/1000000)⟩⟩, ⟨.polynomial 57, [95, 93, 32], ⟨359, true, (43153/125000)⟩⟩, ⟨.polynomial 58, [22, 94, 88], ⟨389, true, (151113/500000)⟩⟩, ⟨.polynomial 72, [29, 16, 31], ⟨468, true, (85131/250000)⟩⟩]
def state38 : List Endpoint := [⟨468, true, (85131/250000)⟩, ⟨389, true, (151113/500000)⟩, ⟨359, true, (43153/125000)⟩, ⟨128, true, (432219/1000000)⟩, ⟨125, true, (221271/500000)⟩, ⟨245, true, (302073/1000000)⟩, ⟨235, true, (343087/1000000)⟩, ⟨17, true, (15073/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨468, true, (85131/250000)⟩, ⟨389, true, (151113/500000)⟩, ⟨359, true, (43153/125000)⟩, ⟨128, true, (432219/1000000)⟩, ⟨125, true, (221271/500000)⟩, ⟨245, true, (302073/1000000)⟩, ⟨235, true, (343087/1000000)⟩, ⟨17, true, (15073/50000)⟩, ⟨59, true, (178613/500000)⟩, ⟨49, true, (217229/500000)⟩, ⟨39, true, (114821/250000)⟩, ⟨124, true, (359367/500000)⟩, ⟨89, true, (179719/250000)⟩, ⟨289, true, (57737/125000)⟩, ⟨37, true, (209047/1000000)⟩, ⟨367, true, (147473/1000000)⟩, ⟨478, true, (62537/500000)⟩, ⟨127, true, (34939/100000)⟩, ⟨457, true, (116073/1000000)⟩, ⟨79, true, (173513/500000)⟩, ⟨378, true, (58113/500000)⟩, ⟨689, true, (93761/250000)⟩, ⟨589, true, (82011/500000)⟩, ⟨248, true, (155877/1000000)⟩, ⟨189, true, (176911/500000)⟩, ⟨123, true, (180329/500000)⟩, ⟨18, true, (25663/62500)⟩, ⟨24, true, (83423/250000)⟩, ⟨38, true, (123543/1000000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨189, false, (303748997483/500000000000)⟩, ⟨389, false, (536459022273/1000000000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨134, false, (173643/200000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨129, false, (18530072197/40000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨78, false, (89779640561/250000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨15, false, (32287535401/50000000000)⟩, ⟨49, false, (201204113423/250000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨39, false, (205249190343/250000000000)⟩, ⟨13, false, (32287535401/50000000000)⟩, ⟨34, false, (40459980423/50000000000)⟩, ⟨29, false, (92238282269/200000000000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (187091421/320000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (20913497171/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (969679797/1600000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 24, 31, 36, 38, 39, 40, 41, 45, 55, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 2, [77, 8, 75, 74, 47], ⟨25, true, (246419/1000000)⟩⟩, ⟨.polynomial 3, [78, 13, 76, 29, 48], ⟨28, true, (24683/200000)⟩⟩, ⟨.polynomial 4, [76, 71, 12, 74, 44], ⟨36, true, (161277/1000000)⟩⟩, ⟨.polynomial 5, [75, 15, 74, 72, 45], ⟨68, true, (187979/1000000)⟩⟩, ⟨.polynomial 73, [29, 27, 72, 15, 40], ⟨234, true, (15619/100000)⟩⟩, ⟨.polynomial 80, [32, 60, 14, 10, 43], ⟨45, true, (48431/250000)⟩⟩, ⟨.polynomial 8, [17, 64, 71, 68, 45], ⟨146, true, (46637/250000)⟩⟩, ⟨.polynomial 9, [11, 65, 72, 67, 46], ⟨156, true, (6127/40000)⟩⟩]
def state39 : List Endpoint := [⟨156, true, (6127/40000)⟩, ⟨146, true, (46637/250000)⟩, ⟨45, true, (48431/250000)⟩, ⟨234, true, (15619/100000)⟩, ⟨68, true, (187979/1000000)⟩, ⟨36, true, (161277/1000000)⟩, ⟨28, true, (24683/200000)⟩, ⟨25, true, (246419/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 12, [81, 25, 15, 75, 59], ⟨147, true, (17149/100000)⟩⟩, ⟨.polynomial 13, [16, 61, 28, 62, 50], ⟨179, true, (2624/15625)⟩⟩, ⟨.polynomial 15, [8, 11, 22, 78, 44], ⟨38, true, (61807/500000)⟩⟩, ⟨.polynomial 16, [37, 63, 23, 64, 41], ⟨78, true, (172909/1000000)⟩⟩, ⟨.polynomial 81, [80, 36, 15, 13, 46], ⟨138, true, (194087/1000000)⟩⟩, ⟨.polynomial 82, [21, 34, 82, 35, 53], ⟨569, true, (85711/500000)⟩⟩, ⟨.polynomial 17, [39, 86, 72, 13, 79, 88, 58], ⟨236, true, (21839/125000)⟩⟩, ⟨.polynomial 62, [37, 88, 27, 33, 23, 31, 58], ⟨479, true, (82349/500000)⟩⟩]
def state40 : List Endpoint := [⟨479, true, (82349/500000)⟩, ⟨236, true, (21839/125000)⟩, ⟨569, true, (85711/500000)⟩, ⟨138, true, (194087/1000000)⟩, ⟨78, true, (172909/1000000)⟩, ⟨38, true, (61807/500000)⟩, ⟨179, true, (2624/15625)⟩, ⟨147, true, (17149/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [41, 32, 3, 83, 84, 7, 52], ⟨347, true, (25101/250000)⟩⟩, ⟨.polynomial 23, [6, 71, 18, 87, 29, 75, 64], ⟨168, true, (129669/1000000)⟩⟩, ⟨.polynomial 76, [12, 70, 73, 6, 26, 34, 63], ⟨578, true, (97881/1000000)⟩⟩, ⟨.polynomial 26, [14, 72, 30, 39, 44, 35, 52], ⟨278, true, (164901/1000000)⟩⟩, ⟨.polynomial 34, [92, 89, 6], ⟨59, true, (178711/500000)⟩⟩, ⟨.polynomial 37, [6, 86, 79], ⟨123, true, (45089/125000)⟩⟩, ⟨.polynomial 66, [88, 2, 3], ⟨258, true, (177891/500000)⟩⟩, ⟨.polynomial 40, [76, 13, 75], ⟨189, true, (22121/62500)⟩⟩]
def state41 : List Endpoint := [⟨189, true, (22121/62500)⟩, ⟨258, true, (177891/500000)⟩, ⟨123, true, (45089/125000)⟩, ⟨59, true, (178711/500000)⟩, ⟨278, true, (164901/1000000)⟩, ⟨578, true, (97881/1000000)⟩, ⟨168, true, (129669/1000000)⟩, ⟨347, true, (25101/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 68, [41, 59], ⟨279, true, (191173/1000000)⟩⟩, ⟨.polynomial 69, [27, 56], ⟨589, true, (164189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 89, 95, 102, 100, 32, 28], ⟨356, true, (6196/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [77, 90, 96, 103, 21, 32, 82], ⟨456, true, (155471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [77, 11, 101, 42, 100, 1, 0], ⟨567, true, (18003/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [77, 87, 99, 26, 17, 49, 82], ⟨678, true, (107853/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [78, 88, 100, 27, 42, 31, 6], ⟨689, true, (75029/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [75, 23, 101, 103, 104, 49, 22], ⟨467, true, (53813/500000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (53813/500000)⟩, ⟨689, true, (75029/200000)⟩, ⟨678, true, (107853/1000000)⟩, ⟨567, true, (18003/125000)⟩, ⟨456, true, (155471/1000000)⟩, ⟨356, true, (6196/15625)⟩, ⟨589, true, (164189/1000000)⟩, ⟨279, true, (191173/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨467, true, (53813/500000)⟩, ⟨689, true, (75029/200000)⟩, ⟨678, true, (107853/1000000)⟩, ⟨567, true, (18003/125000)⟩, ⟨589, true, (164189/1000000)⟩, ⟨279, true, (191173/1000000)⟩, ⟨189, true, (22121/62500)⟩, ⟨258, true, (177891/500000)⟩, ⟨123, true, (45089/125000)⟩, ⟨59, true, (178711/500000)⟩, ⟨278, true, (164901/1000000)⟩, ⟨578, true, (97881/1000000)⟩, ⟨168, true, (129669/1000000)⟩, ⟨347, true, (25101/250000)⟩, ⟨479, true, (82349/500000)⟩, ⟨569, true, (85711/500000)⟩, ⟨146, true, (46637/250000)⟩, ⟨68, true, (187979/1000000)⟩, ⟨28, true, (24683/200000)⟩, ⟨468, true, (85131/250000)⟩, ⟨389, true, (151113/500000)⟩, ⟨245, true, (302073/1000000)⟩, ⟨124, true, (359367/500000)⟩, ⟨289, true, (57737/125000)⟩, ⟨367, true, (147473/1000000)⟩, ⟨356, false, (716287/1000000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨258, false, (7894664301/10000000000)⟩, ⟨249, false, (418820385833/500000000000)⟩, ⟨123, false, (124732455261/200000000000)⟩, ⟨89, false, (435266963831/500000000000)⟩, ⟨59, false, (614318597973/1000000000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨27, false, (35295800557/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (53227062347/100000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 25, 28, 30, 32, 33, 37, 43, 45, 47, 61, 64, 66, 68, 69, 70, 71, 72, 74, 75, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 105, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [33, 15, 52, 54, 18, 7, 23], ⟨268, true, (104917/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,9, false⟩, [33, 2, 53, 18, 10, 5], ⟨569, true, (85783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [32, 16, 7, 52, 53, 47, 22], ⟨378, true, (116229/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [32, 14, 13, 52, 59, 57, 20], ⟨67, true, (26047/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [31, 41, 9, 14, 25, 45, 44], ⟨457, true, (29019/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [31, 19, 47, 18, 13, 27, 52], ⟨127, true, (349451/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [32, 20, 48, 19, 49, 22, 45], ⟨167, true, (26069/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [32, 10, 31, 51, 52, 48, 26], ⟨478, true, (125137/1000000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (125137/1000000)⟩, ⟨167, true, (26069/250000)⟩, ⟨127, true, (349451/1000000)⟩, ⟨457, true, (29019/250000)⟩, ⟨67, true, (26047/250000)⟩, ⟨378, true, (116229/1000000)⟩, ⟨569, true, (85783/500000)⟩, ⟨268, true, (104917/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [4, 10], ⟨89, true, (718891/1000000)⟩⟩, ⟨.polynomial 51, [9, 2], ⟨124, true, (22461/31250)⟩⟩, ⟨.polynomial 79, [64, 62, 8], ⟨59, true, (178783/500000)⟩⟩, ⟨.polynomial 54, [64, 7, 4], ⟨17, true, (37683/125000)⟩⟩, ⟨.polynomial 1, [60, 11, 24], ⟨128, true, (432503/1000000)⟩⟩, ⟨.polynomial 58, [10, 55, 50], ⟨389, true, (302229/1000000)⟩⟩, ⟨.polynomial 8, [4, 57, 62, 60, 45], ⟨146, true, (186551/1000000)⟩⟩, ⟨.polynomial 12, [70, 9, 3, 65, 51], ⟨147, true, (171507/1000000)⟩⟩]
def state44 : List Endpoint := [⟨147, true, (171507/1000000)⟩, ⟨146, true, (186551/1000000)⟩, ⟨389, true, (302229/1000000)⟩, ⟨128, true, (432503/1000000)⟩, ⟨17, true, (37683/125000)⟩, ⟨59, true, (178783/500000)⟩, ⟨124, true, (22461/31250)⟩, ⟨89, true, (718891/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨147, true, (171507/1000000)⟩, ⟨146, true, (186551/1000000)⟩, ⟨389, true, (302229/1000000)⟩, ⟨128, true, (432503/1000000)⟩, ⟨59, true, (178783/500000)⟩, ⟨89, true, (718891/1000000)⟩, ⟨478, true, (125137/1000000)⟩, ⟨457, true, (29019/250000)⟩, ⟨67, true, (26047/250000)⟩, ⟨589, true, (164189/1000000)⟩, ⟨189, true, (22121/62500)⟩, ⟨123, true, (45089/125000)⟩, ⟨349, false, (154298651477/200000000000)⟩, ⟨289, false, (84257478561/100000000000)⟩, ⟨128, false, (24621545653/31250000000)⟩, ⟨58, false, (87053474823/100000000000)⟩, ⟨14, false, (184687/250000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 5, 7, 8, 11, 12, 20, 22, 24, 42, 43, 44, 50, 51, 53, 54, 55, 58, 59, 64, 66, 67, 68, 70, 71] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 81, [24, 10, 3, 2, 13], ⟨138, true, (194203/1000000)⟩⟩, ⟨.polynomial 62, [10, 28, 6, 8, 5, 7, 16], ⟨479, true, (32959/200000)⟩⟩, ⟨.polynomial 63, [13, 8, 1, 25, 26, 2, 16], ⟨347, true, (100457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [15, 1, 23, 0, 24, 4, 22], ⟨167, true, (104277/1000000)⟩⟩]
def state45 : List Endpoint := [⟨167, true, (104277/1000000)⟩, ⟨347, true, (100457/1000000)⟩, ⟨479, true, (32959/200000)⟩, ⟨138, true, (194203/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor2 : Polynomial := [(1,[8]), (-1,[6]), ((-208465/738748),[])]
def factor3 : Polynomial := [(1,[2]),(-1,[4])]
def factor4 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-302229/1000000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1]), ((-38947/250000),[])]
def factor15 : Polynomial := [(-1,[3]), ((173643/200000),[])]
def factor16 : Polynomial := [(1,[0]), ((-129467/1000000),[])]
def factor17 : Polynomial := [(1,[4]), ((-72331/125000),[])]
def factor18 : Polynomial := [(-1,[0]), ((399411/1000000),[])]
def factor19 : Polynomial := [(-1,[4]), ((174823/200000),[])]
def factor20 : Polynomial := [(-1,[1]), ((114859/250000),[])]
def factor21 : Polynomial := [(-1,[9]), ((61073/125000),[])]
def factor22 : Polynomial := [(1,[8]), ((-471309/1000000),[])]
def factor23 : Polynomial := [(-1,[12]), ((463831/1000000),[])]
def factor24 : Polynomial := [(1,[2]), ((-624273/1000000),[])]
def factor25 : Polynomial := [(-1,[2]), ((174823/200000),[])]
def factor26 : Polynomial := [(1,[11]), ((-25893/200000),[])]
def factor27 : Polynomial := [(-1,[13]), (1,[])]
def factor28 : Polynomial := [(-1,[8]), ((390561/500000),[])]
def factor29 : Polynomial := [(-1,[5]), ((173643/200000),[])]
def factor30 : Polynomial := [(1,[7]), ((-387569/1000000),[])]
def factor31 : Polynomial := [(1,[6]), ((-15239/100000),[])]
def factor32 : Polynomial := [(-1,[10]), (1,[])]
def factor33 : Polynomial := [(1,[12]), ((-84217/500000),[])]
def factor34 : Polynomial := [(1,[10]), ((-825447/1000000),[])]
def factor35 : Polynomial := [(1,[13]), ((-848041/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35], [(56,[14, 15]), (30,[16, 17]), (25,[18, 19]), (56,[20, 21]), (8,[16, 22]), (18,[16, 23]), (37,[24, 21]), (5,[25, 26]), (42,[25, 27]), (11,[15, 28]), (18,[19, 29]), (55,[19, 30]), (37,[29, 31]), (71,[29, 22]), (71,[29, 32]), (18,[31, 27]), (14,[28, 26]), (14,[21, 32]), (48,[28, 27]), (48,[21, 33]), (26,[34, 27]), (50,[32, 35]), (90,[26, 33]), (18,[0]), (100,[1, 14]), (63,[1, 25]), (18,[1, 23]), (37,[2, 16]), (10,[3]), (45,[4]), (55,[5]), (18,[6]), (56,[7]), (100,[8]), (63,[9]), (37,[10]), (5,[11]), (71,[12]), (85,[13])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t7
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.lower_separation p.lowerP).2
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hd := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    have hp : 0 ≤ (X 1).1-(X 0).1 := by linarith only [hd]
    have hu := hb (⟨14, false, (184687/250000)⟩) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((184687/250000):ℚ):ℝ) at hu
    rw [← signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)] at hu
    have hl := hb (⟨167, true, (104277/1000000)⟩) (by decide +kernel)
    change (((104277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,1)) at hl
    rw [← signed_areaVars_index (6,7,1) true hs (by decide) (by decide +kernel)] at hl
    have hr := hb (⟨67, true, (26047/250000)⟩) (by decide +kernel)
    change (((26047/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,0)) at hr
    rw [← signed_areaVars_index (6,7,0) false hs (by decide) (by decide +kernel)] at hr
    have hbnd : h-a ≤ (((184687/250000):ℚ):ℝ) := by
      norm_num [sgArea,Bracket.eval,sarea,vertices,sixConfig,nConfig] at hu ⊢
      linarith only [hu]
    have he := ha_line_difference a h (X 0) (X 1)
    have hm := mul_le_mul_of_nonneg_right hbnd hp
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hr he hm ⊢
    nlinarith only [hl,hr,he,hm]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (302229/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((302229/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (38947/250000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (173643/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (129467/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (72331/125000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (399411/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (174823/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (114859/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (61073/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (471309/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (463831/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (624273/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (174823/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (25893/200000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (390561/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (173643/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (387569/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (15239/100000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (84217/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (825447/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (848041/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact weighted_false p hbox hs hstate45


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨9,(61073/125000),true⟩)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmppmmmppmp.bounds_hold p hc  hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage2.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBFQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppmpl
