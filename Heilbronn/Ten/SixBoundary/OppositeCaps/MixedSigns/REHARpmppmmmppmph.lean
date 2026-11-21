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

/-! The scalar contradiction of the HA/RE route Rpmppmmmppmph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppmph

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

def splitBox : Box := [((128311/1000000),(402977/1000000)), ((74781/500000),(461357/1000000)), ((156017/250000),(874361/1000000)), ((4119/8000),(868501/1000000)), ((143073/250000),(874361/1000000)), ((123977/200000),(868501/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(3827/6250)), ((434647/1000000),(390691/500000)), ((61073/125000),(673769/1000000)), ((821701/1000000),1), ((25661/200000),(234581/500000)), ((167167/1000000),(234593/500000)), ((422277/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,4,0) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (7,0,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-45715466679/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-55391614033/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-133159072681/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((1217477641/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,5,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-101106993389/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-15001908159/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-12957371923/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((31984937501/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-685042249/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((33928332151/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-115658175893/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1506460077/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-101201245639/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-223460747/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
  exact ht18

def seeds : List Endpoint := [⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨138, false, (154821577237/250000000000)⟩, ⟨359, false, (353597/500000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨89, false, (217922953779/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨35, false, (874361/1000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (115658175893/1000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨349, true, (314723398131/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (279/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (15001908159/100000000000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8232119721/20000000000)⟩, ⟨249, true, (110161762757/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (209120450889/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (47496742459/250000000000)⟩, ⟨39, true, (68587706279/200000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,7) true (86987111931/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((86987111931/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (379917/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((379917/1000000))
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
    cap_seed hs (0,4,8) false (185049/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((185049/250000))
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
    cap_seed hs (0,2,4) true (154437439017/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((154437439017/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (115658175893/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-115658175893/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (9048445191/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-9048445191/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (314723398131/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-314723398131/1000000000000))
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
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,3,7) true (45715466679/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-45715466679/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (9425054107/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-9425054107/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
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
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(-1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (1,[179, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (1366561/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 7 2 3 1 9
def clause : Clause := [[(-1,[123, 579]), (-1,[139, 257]), (-1,[129, 357]), (1,[239, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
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
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 70, 37], ⟨49, true, (150829/500000)⟩⟩, ⟨.polynomial 1, [59, 56, 34], ⟨128, true, (336019/1000000)⟩⟩, ⟨.polynomial 2, [90, 77, 88, 87, 25], ⟨25, true, (47239/200000)⟩⟩, ⟨.polynomial 3, [91, 71, 89, 86, 26], ⟨28, true, (55017/500000)⟩⟩, ⟨.polynomial 4, [89, 74, 86, 81, 22], ⟨36, true, (142737/1000000)⟩⟩, ⟨.polynomial 5, [82, 73, 81, 75, 23], ⟨68, true, (41949/250000)⟩⟩, ⟨.polynomial 6, [72, 56, 71, 59, 10], ⟨234, true, (121199/1000000)⟩⟩, ⟨.polynomial 7, [87, 69, 85, 70, 35], ⟨147, true, (146481/1000000)⟩⟩]
def state0 : List Endpoint := [⟨147, true, (146481/1000000)⟩, ⟨234, true, (121199/1000000)⟩, ⟨68, true, (41949/250000)⟩, ⟨36, true, (142737/1000000)⟩, ⟨28, true, (55017/500000)⟩, ⟨25, true, (47239/200000)⟩, ⟨128, true, (336019/1000000)⟩, ⟨49, true, (150829/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 53, 66, 61, 24], ⟨146, true, (180547/1000000)⟩⟩, ⟨.polynomial 9, [69, 54, 67, 57, 25], ⟨156, true, (29273/200000)⟩⟩, ⟨.polynomial 10, [76, 45, 66, 58, 23], ⟨139, true, (228663/1000000)⟩⟩, ⟨.polynomial 11, [74, 46, 67, 52, 24], ⟨149, true, (123443/1000000)⟩⟩, ⟨.polynomial 12, [90, 69, 85, 74, 15], ⟨27, true, (8537/62500)⟩⟩, ⟨.polynomial 13, [9, 55, 81, 78, 22], ⟨38, true, (112289/1000000)⟩⟩, ⟨.polynomial 14, [86, 43, 82, 45, 14], ⟨78, true, (74079/500000)⟩⟩, ⟨.polynomial 15, [80, 45, 13, 57, 24], ⟨138, true, (141121/1000000)⟩⟩]
def state1 : List Endpoint := [⟨138, true, (141121/1000000)⟩, ⟨78, true, (74079/500000)⟩, ⟨38, true, (112289/1000000)⟩, ⟨27, true, (8537/62500)⟩, ⟨149, true, (123443/1000000)⟩, ⟨139, true, (228663/1000000)⟩, ⟨156, true, (29273/200000)⟩, ⟨146, true, (180547/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [47, 15, 45, 96, 46, 94, 38], ⟨179, true, (108009/1000000)⟩⟩, ⟨.polynomial 17, [83, 94, 62, 14, 75, 102, 37], ⟨236, true, (16071/100000)⟩⟩, ⟨.polynomial 18, [82, 92, 59, 105, 81, 95, 31], ⟨46, true, (62629/500000)⟩⟩, ⟨.polynomial 19, [83, 92, 60, 6, 79, 97, 34], ⟨57, true, (154383/1000000)⟩⟩, ⟨.polynomial 20, [97, 9, 90, 68, 95, 65, 44], ⟨569, true, (31233/200000)⟩⟩, ⟨.polynomial 21, [9, 3, 77, 73, 82, 66, 36], ⟨369, true, (79827/500000)⟩⟩, ⟨.polynomial 22, [8, 54, 64, 96, 90, 67, 45], ⟨168, true, (30683/250000)⟩⟩, ⟨.polynomial 23, [87, 55, 64, 77, 86, 2, 36], ⟨469, true, (89357/500000)⟩⟩]
def state2 : List Endpoint := [⟨469, true, (89357/500000)⟩, ⟨168, true, (30683/250000)⟩, ⟨369, true, (79827/500000)⟩, ⟨569, true, (31233/200000)⟩, ⟨57, true, (154383/1000000)⟩, ⟨46, true, (62629/500000)⟩, ⟨236, true, (16071/100000)⟩, ⟨179, true, (108009/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [17, 55, 87, 68, 90, 60, 32], ⟨278, true, (117167/1000000)⟩⟩, ⟨.polynomial 25, [12, 103, 87], ⟨24, true, (10081/31250)⟩⟩, ⟨.polynomial 26, [21, 96, 4], ⟨39, true, (395391/1000000)⟩⟩, ⟨.polynomial 27, [8, 101, 18], ⟨14, true, (79761/200000)⟩⟩, ⟨.polynomial 28, [9, 98, 4], ⟨49, true, (99243/250000)⟩⟩, ⟨.polynomial 29, [107, 14, 65], ⟨48, true, (167079/500000)⟩⟩, ⟨.polynomial 30, [107, 104, 20], ⟨15, true, (66473/200000)⟩⟩, ⟨.polynomial 31, [108, 101, 10], ⟨59, true, (68433/200000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (68433/200000)⟩, ⟨15, true, (66473/200000)⟩, ⟨48, true, (167079/500000)⟩, ⟨49, true, (99243/250000)⟩, ⟨14, true, (79761/200000)⟩, ⟨39, true, (395391/1000000)⟩, ⟨24, true, (10081/31250)⟩, ⟨278, true, (117167/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [106, 26, 9], ⟨18, true, (47941/125000)⟩⟩, ⟨.polynomial 33, [15, 91, 78], ⟨123, true, (34671/100000)⟩⟩, ⟨.polynomial 34, [26, 70, 65], ⟨148, true, (332481/1000000)⟩⟩, ⟨.polynomial 35, [66, 18, 64], ⟨189, true, (294009/1000000)⟩⟩, ⟨.polynomial 36, [6, 64], ⟨248, true, (132373/1000000)⟩⟩, ⟨.polynomial 37, [5, 64], ⟨259, true, (93399/500000)⟩⟩, ⟨.polynomial 38, [107, 65], ⟨279, true, (76157/500000)⟩⟩, ⟨.polynomial 39, [5, 49], ⟨239, true, (47011/250000)⟩⟩]
def state4 : List Endpoint := [⟨239, true, (47011/250000)⟩, ⟨279, true, (76157/500000)⟩, ⟨259, true, (93399/500000)⟩, ⟨248, true, (132373/1000000)⟩, ⟨189, true, (294009/1000000)⟩, ⟨148, true, (332481/1000000)⟩, ⟨123, true, (34671/100000)⟩, ⟨18, true, (47941/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [5, 40], ⟨489, true, (133981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [69, 103, 119, 28, 27, 106, 91], ⟨378, true, (95903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [70, 104, 120, 29, 14, 105], ⟨147, true, (164517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [71, 105, 121, 30, 14, 104], ⟨479, true, (1261/10000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [72, 106, 122, 31, 12, 6, 82], ⟨579, true, (144631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [72, 99, 115, 132, 130, 112, 91], ⟨356, true, (85977/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [72, 97, 124, 130, 15, 94, 87], ⟨157, true, (205951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 94, 27, 131, 17, 97, 86], ⟨478, true, (2373/20000)⟩⟩]
def state5 : List Endpoint := [⟨478, true, (2373/20000)⟩, ⟨157, true, (205951/1000000)⟩, ⟨356, true, (85977/250000)⟩, ⟨579, true, (144631/1000000)⟩, ⟨479, true, (1261/10000)⟩, ⟨147, true, (164517/1000000)⟩, ⟨378, true, (95903/1000000)⟩, ⟨489, true, (133981/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨478, true, (2373/20000)⟩, ⟨157, true, (205951/1000000)⟩, ⟨356, true, (85977/250000)⟩, ⟨579, true, (144631/1000000)⟩, ⟨479, true, (1261/10000)⟩, ⟨147, true, (164517/1000000)⟩, ⟨378, true, (95903/1000000)⟩, ⟨489, true, (133981/1000000)⟩, ⟨239, true, (47011/250000)⟩, ⟨279, true, (76157/500000)⟩, ⟨248, true, (132373/1000000)⟩, ⟨189, true, (294009/1000000)⟩, ⟨123, true, (34671/100000)⟩, ⟨18, true, (47941/125000)⟩, ⟨59, true, (68433/200000)⟩, ⟨14, true, (79761/200000)⟩, ⟨39, true, (395391/1000000)⟩, ⟨24, true, (10081/31250)⟩, ⟨278, true, (117167/1000000)⟩, ⟨369, true, (79827/500000)⟩, ⟨569, true, (31233/200000)⟩, ⟨46, true, (62629/500000)⟩, ⟨236, true, (16071/100000)⟩, ⟨138, true, (141121/1000000)⟩, ⟨78, true, (74079/500000)⟩, ⟨38, true, (112289/1000000)⟩, ⟨149, true, (123443/1000000)⟩, ⟨156, true, (29273/200000)⟩, ⟨146, true, (180547/1000000)⟩, ⟨68, true, (41949/250000)⟩, ⟨36, true, (142737/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨359, false, (353597/500000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨89, false, (217922953779/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨35, false, (874361/1000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨349, true, (314723398131/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8232119721/20000000000)⟩, ⟨249, true, (110161762757/250000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209120450889/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47496742459/250000000000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 20, 21, 22, 23, 26, 27, 29, 30, 32, 33, 34, 36, 38, 39, 42, 43, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 86, 87, 88, 89, 90, 91, 93, 95, 96, 97, 98, 99, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 116, 118, 119, 122, 124, 125, 126, 129, 132, 133, 134, 135, 136] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 70, 90, 30, 24, 6, 60], ⟨678, true, (101343/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 28, 91, 93, 18, 86, 85], ⟨246, true, (87123/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 29, 92, 94, 95, 68, 7], ⟨467, true, (25819/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [51, 23, 91, 95, 99, 19], ⟨36, true, (3013/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [52, 24, 92, 96, 59, 39], ⟨356, false, (717233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [51, 75, 84, 27, 87, 78, 31], ⟨469, true, (39713/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [50, 10, 15, 89, 92, 80, 74], ⟨378, true, (113559/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [49, 69, 25, 87, 105, 99, 36], ⟨67, true, (12717/125000)⟩⟩]
def state6 : List Endpoint := [⟨67, true, (12717/125000)⟩, ⟨378, true, (113559/1000000)⟩, ⟨469, true, (39713/200000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨36, true, (3013/20000)⟩, ⟨467, true, (25819/250000)⟩, ⟨246, true, (87123/250000)⟩, ⟨678, true, (101343/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [50, 70, 26, 88, 86, 71, 19], ⟨179, true, (34551/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [49, 70, 86, 88, 95, 32, 77], ⟨368, true, (34877/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 69, 19, 28, 95, 75, 74], ⟨457, true, (56697/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [48, 15, 80, 86, 23, 95, 89], ⟨127, true, (169997/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 16, 81, 87, 82, 40, 73], ⟨167, true, (6471/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [45, 73, 75, 14, 15, 83, 3], ⟨367, true, (33409/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [45, 73, 5, 74, 26, 100, 22], ⟨237, true, (18263/125000)⟩⟩, ⟨.polynomial 41, [29, 72], ⟨259, true, (256233/1000000)⟩⟩]
def state7 : List Endpoint := [⟨259, true, (256233/1000000)⟩, ⟨237, true, (18263/125000)⟩, ⟨367, true, (33409/250000)⟩, ⟨167, true, (6471/62500)⟩, ⟨127, true, (169997/500000)⟩, ⟨457, true, (56697/500000)⟩, ⟨368, true, (34877/250000)⟩, ⟨179, true, (34551/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [103, 73], ⟨289, true, (88839/200000)⟩⟩, ⟨.polynomial 43, [29, 57], ⟨239, true, (113967/500000)⟩⟩, ⟨.polynomial 44, [102, 58], ⟨249, true, (88447/200000)⟩⟩, ⟨.polynomial 45, [11, 18], ⟨89, true, (709929/1000000)⟩⟩, ⟨.polynomial 46, [17, 7], ⟨124, true, (356831/500000)⟩⟩, ⟨.polynomial 47, [17, 109, 40], ⟨39, true, (50413/125000)⟩⟩, ⟨.polynomial 0, [43, 110, 16], ⟨49, true, (416823/1000000)⟩⟩, ⟨.polynomial 48, [113, 15, 10], ⟨17, true, (9321/31250)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (9321/31250)⟩, ⟨49, true, (416823/1000000)⟩, ⟨39, true, (50413/125000)⟩, ⟨124, true, (356831/500000)⟩, ⟨89, true, (709929/1000000)⟩, ⟨249, true, (88447/200000)⟩, ⟨239, true, (113967/500000)⟩, ⟨289, true, (88839/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (9321/31250)⟩, ⟨49, true, (416823/1000000)⟩, ⟨39, true, (50413/125000)⟩, ⟨124, true, (356831/500000)⟩, ⟨89, true, (709929/1000000)⟩, ⟨249, true, (88447/200000)⟩, ⟨239, true, (113967/500000)⟩, ⟨289, true, (88839/200000)⟩, ⟨259, true, (256233/1000000)⟩, ⟨237, true, (18263/125000)⟩, ⟨367, true, (33409/250000)⟩, ⟨127, true, (169997/500000)⟩, ⟨457, true, (56697/500000)⟩, ⟨179, true, (34551/250000)⟩, ⟨378, true, (113559/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨467, true, (25819/250000)⟩, ⟨246, true, (87123/250000)⟩, ⟨478, true, (2373/20000)⟩, ⟨157, true, (205951/1000000)⟩, ⟨579, true, (144631/1000000)⟩, ⟨489, true, (133981/1000000)⟩, ⟨248, true, (132373/1000000)⟩, ⟨123, true, (34671/100000)⟩, ⟨18, true, (47941/125000)⟩, ⟨59, true, (68433/200000)⟩, ⟨14, true, (79761/200000)⟩, ⟨38, true, (112289/1000000)⟩, ⟨156, true, (29273/200000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨89, false, (217922953779/250000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (8232119721/20000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (209120450889/500000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (47496742459/250000000000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 19, 21, 22, 24, 25, 27, 31, 34, 36, 37, 38, 39, 49, 51, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [9, 73, 65], ⟨235, true, (41513/125000)⟩⟩, ⟨.polynomial 50, [76, 74, 13], ⟨245, true, (149697/500000)⟩⟩, ⟨.polynomial 51, [70, 12, 18], ⟨346, true, (41239/125000)⟩⟩, ⟨.polynomial 52, [68, 66, 23], ⟨359, true, (330631/1000000)⟩⟩, ⟨.polynomial 53, [18, 67, 59], ⟨389, true, (299559/1000000)⟩⟩, ⟨.polynomial 54, [61, 18, 60], ⟨189, true, (81051/250000)⟩⟩, ⟨.polynomial 2, [94, 31, 92, 91, 56], ⟨25, true, (121669/500000)⟩⟩, ⟨.polynomial 3, [95, 11, 93, 34, 57], ⟨28, true, (118379/1000000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (118379/1000000)⟩, ⟨25, true, (121669/500000)⟩, ⟨189, true, (81051/250000)⟩, ⟨389, true, (299559/1000000)⟩, ⟨359, true, (330631/1000000)⟩, ⟨346, true, (41239/125000)⟩, ⟨245, true, (149697/500000)⟩, ⟨235, true, (41513/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [93, 85, 10, 89, 53], ⟨36, true, (37961/250000)⟩⟩, ⟨.polynomial 5, [90, 13, 89, 86, 54], ⟨68, true, (170199/1000000)⟩⟩, ⟨.polynomial 55, [33, 32, 86, 13, 48], ⟨234, true, (138809/1000000)⟩⟩, ⟨.polynomial 7, [37, 86, 93, 14, 65], ⟨147, true, (167477/1000000)⟩⟩, ⟨.polynomial 8, [15, 76, 84, 81, 55], ⟨146, true, (183451/1000000)⟩⟩, ⟨.polynomial 10, [36, 72, 84, 79, 53], ⟨139, true, (118171/500000)⟩⟩, ⟨.polynomial 11, [17, 73, 85, 76, 54], ⟨149, true, (125673/1000000)⟩⟩, ⟨.polynomial 12, [97, 26, 15, 90, 47], ⟨27, true, (156241/1000000)⟩⟩]
def state10 : List Endpoint := [⟨27, true, (156241/1000000)⟩, ⟨149, true, (125673/1000000)⟩, ⟨139, true, (118171/500000)⟩, ⟨146, true, (183451/1000000)⟩, ⟨147, true, (167477/1000000)⟩, ⟨234, true, (138809/1000000)⟩, ⟨68, true, (170199/1000000)⟩, ⟨36, true, (37961/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [8, 11, 20, 92, 52], ⟨38, true, (2393/20000)⟩⟩, ⟨.polynomial 56, [0, 11, 41, 12, 61], ⟨138, true, (176301/1000000)⟩⟩, ⟨.polynomial 14, [42, 73, 22, 74, 47], ⟨78, true, (333/2000)⟩⟩, ⟨.polynomial 57, [44, 40, 23, 79, 67], ⟨589, true, (138609/1000000)⟩⟩, ⟨.polynomial 16, [76, 21, 75, 46, 14, 102, 69], ⟨179, true, (143211/1000000)⟩⟩, ⟨.polynomial 17, [44, 102, 85, 14, 93, 106, 68], ⟨236, true, (171467/1000000)⟩⟩, ⟨.polynomial 18, [20, 101, 84, 109, 25, 103, 62], ⟨46, true, (129801/1000000)⟩⟩, ⟨.polynomial 19, [21, 23, 85, 7, 97, 105, 65], ⟨57, true, (170553/1000000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (170553/1000000)⟩, ⟨46, true, (129801/1000000)⟩, ⟨236, true, (171467/1000000)⟩, ⟨179, true, (143211/1000000)⟩, ⟨589, true, (138609/1000000)⟩, ⟨78, true, (333/2000)⟩, ⟨138, true, (176301/1000000)⟩, ⟨38, true, (2393/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [107, 94, 84, 111, 49, 41, 72], ⟨256, true, (36071/200000)⟩⟩, ⟨.polynomial 20, [106, 11, 102, 91, 50, 89, 76], ⟨569, true, (33269/200000)⟩⟩, ⟨.polynomial 21, [11, 4, 97, 23, 31, 90, 68], ⟨369, true, (44537/250000)⟩⟩, ⟨.polynomial 59, [7, 109, 31, 39, 52, 45, 73], ⟨479, true, (9607/62500)⟩⟩, ⟨.polynomial 22, [11, 85, 23, 107, 32, 92, 78], ⟨168, true, (127691/1000000)⟩⟩, ⟨.polynomial 60, [12, 8, 24, 29, 31, 85, 73], ⟨137, true, (165187/1000000)⟩⟩, ⟨.polynomial 24, [19, 86, 33, 44, 53, 48, 65], ⟨278, true, (77771/500000)⟩⟩, ⟨.polynomial 25, [15, 113, 106], ⟨24, true, (342241/1000000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (342241/1000000)⟩, ⟨278, true, (77771/500000)⟩, ⟨137, true, (165187/1000000)⟩, ⟨168, true, (127691/1000000)⟩, ⟨479, true, (9607/62500)⟩, ⟨369, true, (44537/250000)⟩, ⟨569, true, (33269/200000)⟩, ⟨256, true, (36071/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 26, [23, 109, 5], ⟨39, true, (26437/62500)⟩⟩, ⟨.polynomial 27, [10, 112, 20], ⟨14, true, (101563/250000)⟩⟩, ⟨.polynomial 29, [116, 15, 52], ⟨48, true, (7563/20000)⟩⟩, ⟨.polynomial 31, [116, 112, 9], ⟨59, true, (70469/200000)⟩⟩, ⟨.polynomial 61, [12, 17, 94], ⟨58, true, (430053/1000000)⟩⟩, ⟨.polynomial 32, [116, 27, 8], ⟨18, true, (39089/100000)⟩⟩, ⟨.polynomial 33, [16, 110, 102], ⟨123, true, (357467/1000000)⟩⟩, ⟨.polynomial 62, [14, 111, 67], ⟨125, true, (10493/25000)⟩⟩]
def state13 : List Endpoint := [⟨125, true, (10493/25000)⟩, ⟨123, true, (357467/1000000)⟩, ⟨18, true, (39089/100000)⟩, ⟨58, true, (430053/1000000)⟩, ⟨59, true, (70469/200000)⟩, ⟨48, true, (7563/20000)⟩, ⟨14, true, (101563/250000)⟩, ⟨39, true, (26437/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 63, [113, 9, 98], ⟨258, true, (170771/500000)⟩⟩, ⟨.polynomial 64, [109, 104, 13], ⟨349, true, (5308/15625)⟩⟩, ⟨.polynomial 34, [30, 60, 98], ⟨148, true, (379127/1000000)⟩⟩, ⟨.polynomial 35, [99, 22, 98], ⟨189, true, (329211/1000000)⟩⟩, ⟨.polynomial 36, [9, 98], ⟨248, true, (149799/1000000)⟩⟩, ⟨.polynomial 65, [56, 82], ⟨279, true, (92201/500000)⟩⟩, ⟨.polynomial 40, [3, 75], ⟨489, true, (76389/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [101, 122, 129, 31, 13, 50], ⟨147, true, (168599/1000000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (168599/1000000)⟩, ⟨489, true, (76389/500000)⟩, ⟨279, true, (92201/500000)⟩, ⟨248, true, (149799/1000000)⟩, ⟨189, true, (329211/1000000)⟩, ⟨148, true, (379127/1000000)⟩, ⟨349, true, (5308/15625)⟩, ⟨258, true, (170771/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [102, 123, 130, 32, 12, 56, 108], ⟨579, true, (156617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [102, 119, 126, 136, 134, 48, 45], ⟨356, true, (385497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 114, 129, 41, 31, 64, 106], ⟨678, true, (26629/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 115, 130, 42, 55, 46, 7], ⟨689, true, (73097/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [99, 80, 131, 133, 20, 50, 55], ⟨246, true, (368613/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [100, 81, 132, 134, 135, 65, 5], ⟨467, true, (106793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [99, 28, 131, 135, 139, 21], ⟨36, true, (77407/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [100, 29, 132, 136, 18, 59], ⟨68, true, (171981/1000000)⟩⟩]
def state15 : List Endpoint := [⟨68, true, (171981/1000000)⟩, ⟨36, true, (77407/500000)⟩, ⟨467, true, (106793/1000000)⟩, ⟨246, true, (368613/1000000)⟩, ⟨689, true, (73097/200000)⟩, ⟨678, true, (26629/250000)⟩, ⟨356, true, (385497/1000000)⟩, ⟨579, true, (156617/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨68, true, (171981/1000000)⟩, ⟨36, true, (77407/500000)⟩, ⟨467, true, (106793/1000000)⟩, ⟨246, true, (368613/1000000)⟩, ⟨689, true, (73097/200000)⟩, ⟨678, true, (26629/250000)⟩, ⟨356, true, (385497/1000000)⟩, ⟨579, true, (156617/1000000)⟩, ⟨489, true, (76389/500000)⟩, ⟨279, true, (92201/500000)⟩, ⟨248, true, (149799/1000000)⟩, ⟨189, true, (329211/1000000)⟩, ⟨148, true, (379127/1000000)⟩, ⟨349, true, (5308/15625)⟩, ⟨258, true, (170771/500000)⟩, ⟨125, true, (10493/25000)⟩, ⟨123, true, (357467/1000000)⟩, ⟨18, true, (39089/100000)⟩, ⟨59, true, (70469/200000)⟩, ⟨14, true, (101563/250000)⟩, ⟨24, true, (342241/1000000)⟩, ⟨278, true, (77771/500000)⟩, ⟨137, true, (165187/1000000)⟩, ⟨168, true, (127691/1000000)⟩, ⟨479, true, (9607/62500)⟩, ⟨369, true, (44537/250000)⟩, ⟨569, true, (33269/200000)⟩, ⟨256, true, (36071/200000)⟩, ⟨57, true, (170553/1000000)⟩, ⟨46, true, (129801/1000000)⟩, ⟨236, true, (171467/1000000)⟩, ⟨179, true, (143211/1000000)⟩, ⟨138, true, (176301/1000000)⟩, ⟨38, true, (2393/20000)⟩, ⟨149, true, (125673/1000000)⟩, ⟨146, true, (183451/1000000)⟩, ⟨28, true, (118379/1000000)⟩, ⟨389, true, (299559/1000000)⟩, ⟨245, true, (149697/500000)⟩, ⟨124, true, (356831/500000)⟩, ⟨89, true, (709929/1000000)⟩, ⟨249, true, (88447/200000)⟩, ⟨239, true, (113967/500000)⟩, ⟨289, true, (88839/200000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨157, true, (205951/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨135, false, (874361/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 41, 43, 48, 51, 54, 59, 60, 61, 62, 63, 71, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 137, 138, 140, 141, 142, 143, 144] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [61, 26, 92, 95, 36, 14, 43], ⟨268, true, (201199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [61, 81, 89, 31, 42, 14, 35], ⟨469, true, (204063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [62, 82, 90, 32, 17, 84], ⟨156, true, (36891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 27, 12, 93, 94, 86, 40], ⟨378, true, (115831/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [60, 78, 25, 93, 104, 99, 4], ⟨67, true, (4089/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [59, 78, 91, 93, 96, 37, 42], ⟨368, true, (150581/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [59, 77, 15, 27, 44, 83, 82], ⟨457, true, (11563/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 31, 86, 91, 23, 46, 94], ⟨127, true, (346919/1000000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (346919/1000000)⟩, ⟨457, true, (11563/100000)⟩, ⟨368, true, (150581/1000000)⟩, ⟨67, true, (4089/40000)⟩, ⟨378, true, (115831/1000000)⟩, ⟨156, true, (36891/250000)⟩, ⟨469, true, (204063/1000000)⟩, ⟨268, true, (201199/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 32, 87, 92, 88, 43, 81], ⟨167, true, (20777/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 54, 31, 90, 92, 86, 21], ⟨478, true, (123433/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [57, 82, 84, 55, 16, 90, 4], ⟨367, true, (141227/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [57, 82, 42, 83, 28, 51], ⟨78, true, (167621/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [58, 83, 43, 84, 28, 103, 54], ⟨237, true, (19227/125000)⟩⟩, ⟨.polynomial 41, [31, 82], ⟨259, true, (16491/62500)⟩⟩, ⟨.polynomial 42, [54, 83], ⟨289, true, (454391/1000000)⟩⟩, ⟨.polynomial 44, [54, 69], ⟨249, true, (90953/200000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (90953/200000)⟩, ⟨289, true, (454391/1000000)⟩, ⟨259, true, (16491/62500)⟩, ⟨237, true, (19227/125000)⟩, ⟨78, true, (167621/1000000)⟩, ⟨367, true, (141227/1000000)⟩, ⟨478, true, (123433/1000000)⟩, ⟨167, true, (20777/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [11, 21], ⟨89, true, (715591/1000000)⟩⟩, ⟨.polynomial 46, [19, 8], ⟨124, true, (89691/125000)⟩⟩, ⟨.polynomial 47, [19, 110, 43], ⟨39, true, (212981/500000)⟩⟩, ⟨.polynomial 0, [48, 111, 17], ⟨49, true, (26679/62500)⟩⟩, ⟨.polynomial 66, [48, 8, 94], ⟨58, true, (215587/500000)⟩⟩, ⟨.polynomial 48, [115, 16, 12], ⟨17, true, (29911/100000)⟩⟩, ⟨.polynomial 67, [116, 22, 45], ⟨18, true, (12271/31250)⟩⟩, ⟨.polynomial 49, [10, 112, 104], ⟨235, true, (42477/125000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (42477/125000)⟩, ⟨18, true, (12271/31250)⟩, ⟨17, true, (29911/100000)⟩, ⟨58, true, (215587/500000)⟩, ⟨49, true, (26679/62500)⟩, ⟨39, true, (212981/500000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (715591/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨235, true, (42477/125000)⟩, ⟨18, true, (12271/31250)⟩, ⟨17, true, (29911/100000)⟩, ⟨58, true, (215587/500000)⟩, ⟨49, true, (26679/62500)⟩, ⟨39, true, (212981/500000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (715591/1000000)⟩, ⟨249, true, (90953/200000)⟩, ⟨289, true, (454391/1000000)⟩, ⟨259, true, (16491/62500)⟩, ⟨367, true, (141227/1000000)⟩, ⟨478, true, (123433/1000000)⟩, ⟨127, true, (346919/1000000)⟩, ⟨457, true, (11563/100000)⟩, ⟨378, true, (115831/1000000)⟩, ⟨156, true, (36891/250000)⟩, ⟨268, true, (201199/1000000)⟩, ⟨467, true, (106793/1000000)⟩, ⟨246, true, (368613/1000000)⟩, ⟨689, true, (73097/200000)⟩, ⟨678, true, (26629/250000)⟩, ⟨356, true, (385497/1000000)⟩, ⟨579, true, (156617/1000000)⟩, ⟨489, true, (76389/500000)⟩, ⟨248, true, (149799/1000000)⟩, ⟨189, true, (329211/1000000)⟩, ⟨123, true, (357467/1000000)⟩, ⟨59, true, (70469/200000)⟩, ⟨14, true, (101563/250000)⟩, ⟨24, true, (342241/1000000)⟩, ⟨168, true, (127691/1000000)⟩, ⟨256, true, (36071/200000)⟩, ⟨38, true, (2393/20000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 34, 35, 40, 42, 43, 44, 47, 51, 57, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [76, 75, 14], ⟨245, true, (30163/100000)⟩⟩, ⟨.polynomial 68, [33, 75, 17], ⟨125, true, (420919/1000000)⟩⟩, ⟨.polynomial 1, [76, 19, 33], ⟨128, true, (42189/100000)⟩⟩, ⟨.polynomial 52, [71, 69, 26], ⟨359, true, (342617/1000000)⟩⟩, ⟨.polynomial 53, [19, 70, 63], ⟨389, true, (301831/1000000)⟩⟩, ⟨.polynomial 69, [23, 17, 26], ⟨468, true, (168371/500000)⟩⟩, ⟨.polynomial 2, [93, 34, 91, 90, 60], ⟨25, true, (244489/1000000)⟩⟩, ⟨.polynomial 3, [94, 14, 92, 40, 61], ⟨28, true, (121517/1000000)⟩⟩]
def state19 : List Endpoint := [⟨28, true, (121517/1000000)⟩, ⟨25, true, (244489/1000000)⟩, ⟨468, true, (168371/500000)⟩, ⟨389, true, (301831/1000000)⟩, ⟨359, true, (342617/1000000)⟩, ⟨128, true, (42189/100000)⟩, ⟨125, true, (420919/1000000)⟩, ⟨245, true, (30163/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 4, [92, 86, 13, 89, 57], ⟨36, true, (155263/1000000)⟩⟩, ⟨.polynomial 5, [90, 16, 12, 87, 58], ⟨68, true, (43251/250000)⟩⟩, ⟨.polynomial 55, [37, 35, 87, 16, 53], ⟨234, true, (37179/250000)⟩⟩, ⟨.polynomial 70, [41, 76, 40, 10, 58], ⟨45, true, (192909/1000000)⟩⟩, ⟨.polynomial 7, [41, 88, 94, 18, 70], ⟨147, true, (169181/1000000)⟩⟩, ⟨.polynomial 8, [19, 80, 87, 84, 61], ⟨146, true, (184023/1000000)⟩⟩, ⟨.polynomial 10, [41, 76, 87, 83, 59], ⟨139, true, (118781/500000)⟩⟩, ⟨.polynomial 11, [21, 77, 88, 80, 60], ⟨149, true, (3941/31250)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (3941/31250)⟩, ⟨139, true, (118781/500000)⟩, ⟨146, true, (184023/1000000)⟩, ⟨147, true, (169181/1000000)⟩, ⟨45, true, (192909/1000000)⟩, ⟨234, true, (37179/250000)⟩, ⟨68, true, (43251/250000)⟩, ⟨36, true, (155263/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 12, [98, 29, 18, 92, 54], ⟨27, true, (158141/1000000)⟩⟩, ⟨.polynomial 13, [9, 12, 24, 94, 58], ⟨38, true, (15213/125000)⟩⟩, ⟨.polynomial 14, [19, 77, 25, 78, 53], ⟨78, true, (33751/200000)⟩⟩, ⟨.polynomial 15, [96, 45, 16, 14, 60], ⟨138, true, (186229/1000000)⟩⟩, ⟨.polynomial 57, [48, 44, 27, 83, 72], ⟨589, true, (149157/1000000)⟩⟩, ⟨.polynomial 16, [81, 25, 80, 50, 47, 103, 74], ⟨179, true, (146037/1000000)⟩⟩, ⟨.polynomial 17, [49, 103, 89, 15, 96, 106, 73], ⟨236, true, (86589/500000)⟩⟩, ⟨.polynomial 18, [22, 103, 88, 109, 29, 104, 68], ⟨46, true, (130493/1000000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (130493/1000000)⟩, ⟨236, true, (86589/500000)⟩, ⟨179, true, (146037/1000000)⟩, ⟨589, true, (149157/1000000)⟩, ⟨138, true, (186229/1000000)⟩, ⟨78, true, (33751/200000)⟩, ⟨38, true, (15213/125000)⟩, ⟨27, true, (158141/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [23, 26, 89, 7, 22, 106, 71], ⟨57, true, (172897/1000000)⟩⟩, ⟨.polynomial 71, [94, 103, 92, 53, 47, 104, 79], ⟨156, true, (148929/1000000)⟩⟩, ⟨.polynomial 58, [14, 98, 89, 112, 54, 45, 78], ⟨256, true, (12117/62500)⟩⟩, ⟨.polynomial 20, [108, 12, 105, 96, 55, 94, 82], ⟨569, true, (167983/1000000)⟩⟩, ⟨.polynomial 59, [7, 110, 35, 42, 56, 40, 78], ⟨479, true, (20091/125000)⟩⟩, ⟨.polynomial 72, [56, 41, 9, 105, 106, 16, 72], ⟨347, true, (95423/1000000)⟩⟩, ⟨.polynomial 73, [57, 53, 15, 105, 103, 98, 67], ⟨239, true, (119587/500000)⟩⟩, ⟨.polynomial 22, [13, 92, 26, 111, 38, 98, 85], ⟨168, true, (6441/50000)⟩⟩]
def state22 : List Endpoint := [⟨168, true, (6441/50000)⟩, ⟨239, true, (119587/500000)⟩, ⟨347, true, (95423/1000000)⟩, ⟨479, true, (20091/125000)⟩, ⟨569, true, (167983/1000000)⟩, ⟨256, true, (12117/62500)⟩, ⟨156, true, (148929/1000000)⟩, ⟨57, true, (172897/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 74, [59, 52, 12, 104, 109, 93, 75], ⟨369, true, (193647/1000000)⟩⟩, ⟨.polynomial 75, [21, 92, 96, 14, 61, 45, 85], ⟨578, true, (47781/500000)⟩⟩, ⟨.polynomial 24, [23, 94, 40, 49, 61, 46, 74], ⟨278, true, (20303/125000)⟩⟩, ⟨.polynomial 25, [18, 117, 111], ⟨24, true, (344141/1000000)⟩⟩, ⟨.polynomial 26, [27, 114, 3], ⟨39, true, (44191/100000)⟩⟩, ⟨.polynomial 27, [13, 117, 23], ⟨14, true, (101879/250000)⟩⟩, ⟨.polynomial 29, [120, 19, 50], ⟨48, true, (96297/250000)⟩⟩, ⟨.polynomial 30, [120, 119, 13], ⟨15, true, (334929/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (334929/1000000)⟩, ⟨48, true, (96297/250000)⟩, ⟨14, true, (101879/250000)⟩, ⟨39, true, (44191/100000)⟩, ⟨24, true, (344141/1000000)⟩, ⟨278, true, (20303/125000)⟩, ⟨578, true, (47781/500000)⟩, ⟨369, true, (193647/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [121, 118, 12], ⟨59, true, (353983/1000000)⟩⟩, ⟨.polynomial 61, [16, 22, 7], ⟨58, true, (218607/500000)⟩⟩, ⟨.polynomial 32, [122, 32, 10], ⟨18, true, (49353/125000)⟩⟩, ⟨.polynomial 33, [20, 117, 110], ⟨123, true, (179589/500000)⟩⟩, ⟨.polynomial 62, [17, 118, 18], ⟨125, true, (435801/1000000)⟩⟩, ⟨.polynomial 63, [120, 10, 11], ⟨258, true, (175493/500000)⟩⟩, ⟨.polynomial 64, [16, 112, 17], ⟨349, true, (349151/1000000)⟩⟩, ⟨.polynomial 34, [34, 59, 107], ⟨148, true, (192807/500000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (192807/500000)⟩, ⟨349, true, (349151/1000000)⟩, ⟨258, true, (175493/500000)⟩, ⟨125, true, (435801/1000000)⟩, ⟨123, true, (179589/500000)⟩, ⟨18, true, (49353/125000)⟩, ⟨58, true, (218607/500000)⟩, ⟨59, true, (353983/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨148, true, (192807/500000)⟩, ⟨349, true, (349151/1000000)⟩, ⟨258, true, (175493/500000)⟩, ⟨125, true, (435801/1000000)⟩, ⟨123, true, (179589/500000)⟩, ⟨18, true, (49353/125000)⟩, ⟨58, true, (218607/500000)⟩, ⟨59, true, (353983/1000000)⟩, ⟨15, true, (334929/1000000)⟩, ⟨48, true, (96297/250000)⟩, ⟨14, true, (101879/250000)⟩, ⟨39, true, (44191/100000)⟩, ⟨24, true, (344141/1000000)⟩, ⟨278, true, (20303/125000)⟩, ⟨578, true, (47781/500000)⟩, ⟨369, true, (193647/1000000)⟩, ⟨168, true, (6441/50000)⟩, ⟨239, true, (119587/500000)⟩, ⟨347, true, (95423/1000000)⟩, ⟨479, true, (20091/125000)⟩, ⟨569, true, (167983/1000000)⟩, ⟨256, true, (12117/62500)⟩, ⟨156, true, (148929/1000000)⟩, ⟨57, true, (172897/1000000)⟩, ⟨46, true, (130493/1000000)⟩, ⟨236, true, (86589/500000)⟩, ⟨179, true, (146037/1000000)⟩, ⟨138, true, (186229/1000000)⟩, ⟨78, true, (33751/200000)⟩, ⟨38, true, (15213/125000)⟩, ⟨27, true, (158141/1000000)⟩, ⟨149, true, (3941/31250)⟩, ⟨146, true, (184023/1000000)⟩, ⟨45, true, (192909/1000000)⟩, ⟨36, true, (155263/1000000)⟩, ⟨28, true, (121517/1000000)⟩, ⟨468, true, (168371/500000)⟩, ⟨389, true, (301831/1000000)⟩, ⟨359, true, (342617/1000000)⟩, ⟨245, true, (30163/100000)⟩, ⟨235, true, (42477/125000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (715591/1000000)⟩, ⟨249, true, (90953/200000)⟩, ⟨289, true, (454391/1000000)⟩, ⟨259, true, (16491/62500)⟩, ⟨367, true, (141227/1000000)⟩, ⟨127, true, (346919/1000000)⟩, ⟨457, true, (11563/100000)⟩, ⟨378, true, (115831/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 34, 36, 39, 40, 42, 43, 44, 47, 48, 54, 55, 56, 57, 58, 59, 61, 62, 63, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 131, 132, 133, 134, 135] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [76, 26, 75], ⟨189, true, (332037/1000000)⟩⟩, ⟨.polynomial 36, [10, 75], ⟨248, true, (38147/250000)⟩⟩, ⟨.polynomial 65, [49, 60], ⟨279, true, (94079/500000)⟩⟩, ⟨.polynomial 40, [3, 54], ⟨489, true, (2428/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [78, 96, 101, 34, 14, 45], ⟨147, true, (169371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [79, 97, 102, 35, 13, 8, 86], ⟨157, true, (3249/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [80, 98, 103, 36, 13, 51, 85], ⟨579, true, (158011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [80, 95, 101, 108, 106, 47, 45], ⟨356, true, (393109/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (393109/1000000)⟩, ⟨579, true, (158011/1000000)⟩, ⟨157, true, (3249/15625)⟩, ⟨147, true, (169371/1000000)⟩, ⟨489, true, (2428/15625)⟩, ⟨279, true, (94079/500000)⟩, ⟨248, true, (38147/250000)⟩, ⟨189, true, (332037/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [81, 96, 102, 109, 41, 47, 87], ⟨456, true, (38693/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [81, 27, 106, 107, 105, 1, 0], ⟨567, true, (144887/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 93, 105, 44, 38, 59, 86], ⟨678, true, (53583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 94, 106, 45, 53, 48, 10], ⟨689, true, (368533/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 34, 107, 108, 24, 51, 53], ⟨246, true, (14847/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [80, 35, 108, 109, 110, 61, 8], ⟨467, true, (53613/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [79, 34, 108, 110, 113, 25], ⟨36, true, (39417/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [80, 35, 109, 111, 21, 57], ⟨68, true, (34783/200000)⟩⟩]
def state26 : List Endpoint := [⟨68, true, (34783/200000)⟩, ⟨36, true, (39417/250000)⟩, ⟨467, true, (53613/500000)⟩, ⟨246, true, (14847/40000)⟩, ⟨689, true, (368533/1000000)⟩, ⟨678, true, (53583/500000)⟩, ⟨567, true, (144887/1000000)⟩, ⟨456, true, (38693/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [81, 36, 110, 112, 51, 18, 60], ⟨268, true, (206353/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 100, 107, 42, 60, 18, 48], ⟨469, true, (103809/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [82, 101, 108, 43, 21, 103], ⟨156, true, (7497/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 38, 16, 111, 112, 105, 56], ⟨378, true, (58041/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [80, 34, 33, 111, 121, 116, 4], ⟨67, true, (102451/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [79, 98, 109, 111, 114, 48, 58], ⟨368, true, (38251/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [79, 97, 19, 35, 61, 102, 101], ⟨457, true, (927/8000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [78, 42, 105, 41, 27, 64, 112], ⟨127, true, (348453/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (348453/1000000)⟩, ⟨457, true, (927/8000)⟩, ⟨368, true, (38251/250000)⟩, ⟨67, true, (102451/1000000)⟩, ⟨378, true, (58041/500000)⟩, ⟨156, true, (7497/50000)⟩, ⟨469, true, (103809/500000)⟩, ⟨268, true, (206353/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨127, true, (348453/1000000)⟩, ⟨457, true, (927/8000)⟩, ⟨368, true, (38251/250000)⟩, ⟨67, true, (102451/1000000)⟩, ⟨378, true, (58041/500000)⟩, ⟨156, true, (7497/50000)⟩, ⟨469, true, (103809/500000)⟩, ⟨268, true, (206353/1000000)⟩, ⟨68, true, (34783/200000)⟩, ⟨36, true, (39417/250000)⟩, ⟨467, true, (53613/500000)⟩, ⟨246, true, (14847/40000)⟩, ⟨689, true, (368533/1000000)⟩, ⟨678, true, (53583/500000)⟩, ⟨567, true, (144887/1000000)⟩, ⟨356, true, (393109/1000000)⟩, ⟨579, true, (158011/1000000)⟩, ⟨157, true, (3249/15625)⟩, ⟨489, true, (2428/15625)⟩, ⟨248, true, (38147/250000)⟩, ⟨189, true, (332037/1000000)⟩, ⟨123, true, (179589/500000)⟩, ⟨18, true, (49353/125000)⟩, ⟨59, true, (353983/1000000)⟩, ⟨14, true, (101879/250000)⟩, ⟨24, true, (344141/1000000)⟩, ⟨578, true, (47781/500000)⟩, ⟨369, true, (193647/1000000)⟩, ⟨168, true, (6441/50000)⟩, ⟨239, true, (119587/500000)⟩, ⟨347, true, (95423/1000000)⟩, ⟨479, true, (20091/125000)⟩, ⟨256, true, (12117/62500)⟩, ⟨57, true, (172897/1000000)⟩, ⟨46, true, (130493/1000000)⟩, ⟨179, true, (146037/1000000)⟩, ⟨38, true, (15213/125000)⟩, ⟨146, true, (184023/1000000)⟩, ⟨468, true, (168371/500000)⟩, ⟨124, true, (89691/125000)⟩, ⟨89, true, (715591/1000000)⟩, ⟨367, true, (141227/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 28, 29, 31, 34, 36, 38, 39, 40, 41, 42, 43, 45, 47, 48, 50, 53, 56, 60, 65, 66, 70, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 31, 74, 30, 75, 37, 69], ⟨167, true, (51977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 15, 42, 77, 79, 73, 39], ⟨478, true, (31151/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 70, 28, 19, 17, 77, 4], ⟨367, true, (8929/62500)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [46, 70, 38, 71, 25, 43], ⟨78, true, (84541/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [47, 71, 39, 72, 25, 89, 33], ⟨237, true, (38947/250000)⟩⟩, ⟨.polynomial 41, [28, 70], ⟨259, true, (265083/1000000)⟩⟩, ⟨.polynomial 42, [46, 71], ⟨289, true, (91603/200000)⟩⟩, ⟨.polynomial 44, [46, 57], ⟨249, true, (114307/250000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (114307/250000)⟩, ⟨289, true, (91603/200000)⟩, ⟨259, true, (265083/1000000)⟩, ⟨237, true, (38947/250000)⟩, ⟨78, true, (84541/500000)⟩, ⟨367, true, (8929/62500)⟩, ⟨478, true, (31151/250000)⟩, ⟨167, true, (51977/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 45, [11, 21], ⟨89, true, (716467/1000000)⟩⟩, ⟨.polynomial 46, [19, 8], ⟨124, true, (71803/100000)⟩⟩, ⟨.polynomial 47, [19, 96, 37], ⟨39, true, (88863/200000)⟩⟩, ⟨.polynomial 0, [45, 97, 17], ⟨49, true, (431111/1000000)⟩⟩, ⟨.polynomial 66, [45, 8, 38], ⟨58, true, (437541/1000000)⟩⟩, ⟨.polynomial 48, [100, 16, 12], ⟨17, true, (59881/200000)⟩⟩, ⟨.polynomial 67, [101, 22, 42], ⟨18, true, (79147/200000)⟩⟩, ⟨.polynomial 49, [10, 98, 91], ⟨235, true, (85447/250000)⟩⟩]
def state29 : List Endpoint := [⟨235, true, (85447/250000)⟩, ⟨18, true, (79147/200000)⟩, ⟨17, true, (59881/200000)⟩, ⟨58, true, (437541/1000000)⟩, ⟨49, true, (431111/1000000)⟩, ⟨39, true, (88863/200000)⟩, ⟨124, true, (71803/100000)⟩, ⟨89, true, (716467/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [100, 99, 17], ⟨245, true, (483/1600)⟩⟩, ⟨.polynomial 68, [49, 99, 22], ⟨125, true, (109203/250000)⟩⟩, ⟨.polynomial 1, [100, 25, 46], ⟨128, true, (428173/1000000)⟩⟩, ⟨.polynomial 52, [95, 93, 35], ⟨359, true, (344011/1000000)⟩⟩, ⟨.polynomial 53, [24, 94, 87], ⟨389, true, (151041/500000)⟩⟩, ⟨.polynomial 69, [31, 19, 34], ⟨468, true, (84749/250000)⟩⟩, ⟨.polynomial 2, [116, 45, 114, 113, 84], ⟨25, true, (9787/40000)⟩⟩, ⟨.polynomial 3, [117, 14, 115, 59, 85], ⟨28, true, (15289/125000)⟩⟩]
def state30 : List Endpoint := [⟨28, true, (15289/125000)⟩, ⟨25, true, (9787/40000)⟩, ⟨468, true, (84749/250000)⟩, ⟨389, true, (151041/500000)⟩, ⟨359, true, (344011/1000000)⟩, ⟨128, true, (428173/1000000)⟩, ⟨125, true, (109203/250000)⟩, ⟨245, true, (483/1600)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨28, true, (15289/125000)⟩, ⟨25, true, (9787/40000)⟩, ⟨468, true, (84749/250000)⟩, ⟨389, true, (151041/500000)⟩, ⟨359, true, (344011/1000000)⟩, ⟨128, true, (428173/1000000)⟩, ⟨125, true, (109203/250000)⟩, ⟨245, true, (483/1600)⟩, ⟨235, true, (85447/250000)⟩, ⟨18, true, (79147/200000)⟩, ⟨17, true, (59881/200000)⟩, ⟨58, true, (437541/1000000)⟩, ⟨49, true, (431111/1000000)⟩, ⟨39, true, (88863/200000)⟩, ⟨124, true, (71803/100000)⟩, ⟨89, true, (716467/1000000)⟩, ⟨249, true, (114307/250000)⟩, ⟨289, true, (91603/200000)⟩, ⟨259, true, (265083/1000000)⟩, ⟨367, true, (8929/62500)⟩, ⟨478, true, (31151/250000)⟩, ⟨127, true, (348453/1000000)⟩, ⟨457, true, (927/8000)⟩, ⟨378, true, (58041/500000)⟩, ⟨246, true, (14847/40000)⟩, ⟨689, true, (368533/1000000)⟩, ⟨579, true, (158011/1000000)⟩, ⟨489, true, (2428/15625)⟩, ⟨248, true, (38147/250000)⟩, ⟨189, true, (332037/1000000)⟩, ⟨123, true, (179589/500000)⟩, ⟨59, true, (353983/1000000)⟩, ⟨14, true, (101879/250000)⟩, ⟨24, true, (344141/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 28, 35, 36, 40, 42, 43, 44, 45, 47, 48, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 4, [83, 78, 13, 80, 49], ⟨36, true, (158031/1000000)⟩⟩, ⟨.polynomial 5, [81, 16, 12, 79, 50], ⟨68, true, (174097/1000000)⟩⟩, ⟨.polynomial 55, [32, 30, 79, 16, 45], ⟨234, true, (150329/1000000)⟩⟩, ⟨.polynomial 70, [36, 68, 35, 10, 50], ⟨45, true, (193751/1000000)⟩⟩, ⟨.polynomial 7, [36, 80, 85, 18, 62], ⟨147, true, (84723/500000)⟩⟩, ⟨.polynomial 8, [19, 72, 79, 76, 53], ⟨146, true, (184097/1000000)⟩⟩, ⟨.polynomial 9, [12, 73, 80, 75, 54], ⟨156, true, (150089/1000000)⟩⟩, ⟨.polynomial 10, [37, 69, 80, 76, 52], ⟨139, true, (59439/250000)⟩⟩]
def state31 : List Endpoint := [⟨139, true, (59439/250000)⟩, ⟨156, true, (150089/1000000)⟩, ⟨146, true, (184097/1000000)⟩, ⟨147, true, (84723/500000)⟩, ⟨45, true, (193751/1000000)⟩, ⟨234, true, (150329/1000000)⟩, ⟨68, true, (174097/1000000)⟩, ⟨36, true, (158031/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 11, [22, 70, 81, 73, 53], ⟨149, true, (15771/125000)⟩⟩, ⟨.polynomial 12, [90, 30, 19, 85, 47], ⟨27, true, (158589/1000000)⟩⟩, ⟨.polynomial 13, [10, 13, 25, 87, 51], ⟨38, true, (3053/25000)⟩⟩, ⟨.polynomial 14, [20, 70, 26, 71, 46], ⟨78, true, (84677/500000)⟩⟩, ⟨.polynomial 15, [89, 41, 17, 15, 53], ⟨138, true, (94451/500000)⟩⟩, ⟨.polynomial 57, [44, 40, 28, 76, 65], ⟨589, true, (30143/200000)⟩⟩, ⟨.polynomial 16, [74, 26, 73, 46, 43, 95, 67], ⟨179, true, (29417/200000)⟩⟩, ⟨.polynomial 17, [45, 95, 82, 16, 89, 98, 66], ⟨236, true, (3469/20000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (3469/20000)⟩, ⟨179, true, (29417/200000)⟩, ⟨589, true, (30143/200000)⟩, ⟨138, true, (94451/500000)⟩, ⟨78, true, (84677/500000)⟩, ⟨38, true, (3053/25000)⟩, ⟨27, true, (158589/1000000)⟩, ⟨149, true, (15771/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 18, [23, 95, 81, 101, 30, 96, 61], ⟨46, true, (130577/1000000)⟩⟩, ⟨.polynomial 19, [24, 27, 82, 7, 23, 98, 64], ⟨57, true, (174853/1000000)⟩⟩, ⟨.polynomial 58, [14, 90, 81, 103, 49, 42, 70], ⟨256, true, (195841/1000000)⟩⟩, ⟨.polynomial 20, [99, 11, 97, 88, 50, 86, 74], ⟨569, true, (84123/500000)⟩⟩, ⟨.polynomial 59, [6, 101, 35, 42, 51, 40, 70], ⟨479, true, (506/3125)⟩⟩, ⟨.polynomial 72, [51, 41, 8, 97, 98, 16, 64], ⟨347, true, (48271/500000)⟩⟩, ⟨.polynomial 73, [52, 48, 14, 97, 95, 90, 59], ⟨239, true, (240983/1000000)⟩⟩, ⟨.polynomial 22, [12, 84, 26, 102, 38, 90, 77], ⟨168, true, (25799/200000)⟩⟩]
def state33 : List Endpoint := [⟨168, true, (25799/200000)⟩, ⟨239, true, (240983/1000000)⟩, ⟨347, true, (48271/500000)⟩, ⟨479, true, (506/3125)⟩, ⟨569, true, (84123/500000)⟩, ⟨256, true, (195841/1000000)⟩, ⟨57, true, (174853/1000000)⟩, ⟨46, true, (130577/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 74, [54, 49, 11, 96, 101, 85, 67], ⟨369, true, (196081/1000000)⟩⟩, ⟨.polynomial 75, [21, 84, 88, 13, 56, 45, 77], ⟨578, true, (96493/1000000)⟩⟩, ⟨.polynomial 24, [23, 86, 40, 49, 56, 46, 66], ⟨278, true, (163599/1000000)⟩⟩, ⟨.polynomial 25, [17, 108, 103], ⟨24, true, (344589/1000000)⟩⟩, ⟨.polynomial 26, [27, 106, 3], ⟨39, true, (55889/125000)⟩⟩, ⟨.polynomial 27, [12, 108, 23], ⟨14, true, (203837/500000)⟩⟩, ⟨.polynomial 29, [111, 18, 50], ⟨48, true, (193479/500000)⟩⟩, ⟨.polynomial 30, [111, 110, 24], ⟨15, true, (336089/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (336089/1000000)⟩, ⟨48, true, (193479/500000)⟩, ⟨14, true, (203837/500000)⟩, ⟨39, true, (55889/125000)⟩, ⟨24, true, (344589/1000000)⟩, ⟨278, true, (163599/1000000)⟩, ⟨578, true, (96493/1000000)⟩, ⟨369, true, (196081/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 31, [112, 110, 12], ⟨59, true, (177123/500000)⟩⟩, ⟨.polynomial 61, [15, 21, 7], ⟨58, true, (4407/10000)⟩⟩, ⟨.polynomial 32, [113, 32, 10], ⟨18, true, (99023/250000)⟩⟩, ⟨.polynomial 33, [19, 109, 102], ⟨123, true, (7189/20000)⟩⟩, ⟨.polynomial 62, [17, 110, 29], ⟨125, true, (43893/100000)⟩⟩, ⟨.polynomial 63, [112, 10, 11], ⟨258, true, (88273/250000)⟩⟩, ⟨.polynomial 64, [16, 104, 17], ⟨349, true, (175731/500000)⟩⟩, ⟨.polynomial 34, [34, 59, 99], ⟨148, true, (7741/20000)⟩⟩]
def state35 : List Endpoint := [⟨148, true, (7741/20000)⟩, ⟨349, true, (175731/500000)⟩, ⟨258, true, (88273/250000)⟩, ⟨125, true, (43893/100000)⟩, ⟨123, true, (7189/20000)⟩, ⟨18, true, (99023/250000)⟩, ⟨58, true, (4407/10000)⟩, ⟨59, true, (177123/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [100, 25, 99], ⟨189, true, (66617/200000)⟩⟩, ⟨.polynomial 36, [10, 99], ⟨248, true, (153289/1000000)⟩⟩, ⟨.polynomial 65, [63, 84], ⟨279, true, (18899/100000)⟩⟩, ⟨.polynomial 40, [3, 78], ⟨489, true, (155971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [102, 120, 125, 34, 14, 58], ⟨147, true, (16947/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [103, 121, 126, 35, 13, 8, 110], ⟨157, true, (208581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [104, 122, 127, 36, 13, 64, 109], ⟨579, true, (39559/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [104, 119, 125, 132, 130, 55, 51], ⟨356, true, (394571/1000000)⟩⟩]
def state36 : List Endpoint := [⟨356, true, (394571/1000000)⟩, ⟨579, true, (39559/250000)⟩, ⟨157, true, (208581/1000000)⟩, ⟨147, true, (16947/100000)⟩, ⟨489, true, (155971/1000000)⟩, ⟨279, true, (18899/100000)⟩, ⟨248, true, (153289/1000000)⟩, ⟨189, true, (66617/200000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨356, true, (394571/1000000)⟩, ⟨579, true, (39559/250000)⟩, ⟨157, true, (208581/1000000)⟩, ⟨147, true, (16947/100000)⟩, ⟨489, true, (155971/1000000)⟩, ⟨279, true, (18899/100000)⟩, ⟨248, true, (153289/1000000)⟩, ⟨189, true, (66617/200000)⟩, ⟨349, true, (175731/500000)⟩, ⟨258, true, (88273/250000)⟩, ⟨125, true, (43893/100000)⟩, ⟨123, true, (7189/20000)⟩, ⟨18, true, (99023/250000)⟩, ⟨58, true, (4407/10000)⟩, ⟨59, true, (177123/500000)⟩, ⟨14, true, (203837/500000)⟩, ⟨39, true, (55889/125000)⟩, ⟨24, true, (344589/1000000)⟩, ⟨278, true, (163599/1000000)⟩, ⟨578, true, (96493/1000000)⟩, ⟨369, true, (196081/1000000)⟩, ⟨168, true, (25799/200000)⟩, ⟨239, true, (240983/1000000)⟩, ⟨347, true, (48271/500000)⟩, ⟨479, true, (506/3125)⟩, ⟨569, true, (84123/500000)⟩, ⟨256, true, (195841/1000000)⟩, ⟨57, true, (174853/1000000)⟩, ⟨46, true, (130577/1000000)⟩, ⟨236, true, (3469/20000)⟩, ⟨179, true, (29417/200000)⟩, ⟨138, true, (94451/500000)⟩, ⟨78, true, (84677/500000)⟩, ⟨38, true, (3053/25000)⟩, ⟨149, true, (15771/125000)⟩, ⟨156, true, (150089/1000000)⟩, ⟨146, true, (184097/1000000)⟩, ⟨45, true, (193751/1000000)⟩, ⟨36, true, (158031/1000000)⟩, ⟨28, true, (15289/125000)⟩, ⟨468, true, (84749/250000)⟩, ⟨389, true, (151041/500000)⟩, ⟨245, true, (483/1600)⟩, ⟨124, true, (71803/100000)⟩, ⟨89, true, (716467/1000000)⟩, ⟨249, true, (114307/250000)⟩, ⟨289, true, (91603/200000)⟩, ⟨367, true, (8929/62500)⟩, ⟨457, true, (927/8000)⟩, ⟨378, true, (58041/500000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 41, 42, 44, 47, 48, 50, 51, 55, 62, 63, 64, 65, 67, 70, 71, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [73, 88, 94, 101, 37, 42, 79], ⟨456, true, (15499/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [73, 24, 98, 99, 97, 1, 0], ⟨567, true, (145117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [73, 85, 97, 40, 34, 51, 78], ⟨678, true, (13411/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [74, 86, 98, 41, 47, 44, 10], ⟨689, true, (184599/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [71, 39, 99, 100, 21, 46, 47], ⟨246, true, (371581/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [72, 40, 100, 101, 102, 53, 8], ⟨467, true, (4291/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [71, 31, 100, 102, 105, 22], ⟨36, true, (158453/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [72, 32, 101, 103, 20, 51], ⟨68, true, (174573/1000000)⟩⟩]
def state37 : List Endpoint := [⟨68, true, (174573/1000000)⟩, ⟨36, true, (158453/1000000)⟩, ⟨467, true, (4291/40000)⟩, ⟨246, true, (371581/1000000)⟩, ⟨689, true, (184599/500000)⟩, ⟨678, true, (13411/125000)⟩, ⟨567, true, (145117/1000000)⟩, ⟨456, true, (15499/100000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [73, 33, 102, 104, 47, 17, 54], ⟨268, true, (207773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [73, 92, 99, 38, 54, 17, 43], ⟨469, true, (208363/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [74, 93, 100, 39, 20, 95], ⟨156, true, (75201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 35, 16, 103, 104, 97, 52], ⟨378, true, (11611/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [72, 31, 30, 103, 113, 108, 4], ⟨67, true, (1602/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 90, 101, 103, 106, 44, 54], ⟨368, true, (30717/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 89, 19, 32, 56, 94, 93], ⟨457, true, (57951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [70, 39, 97, 38, 26, 58, 104], ⟨127, true, (174347/500000)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (174347/500000)⟩, ⟨457, true, (57951/500000)⟩, ⟨368, true, (30717/200000)⟩, ⟨67, true, (1602/15625)⟩, ⟨378, true, (11611/100000)⟩, ⟨156, true, (75201/500000)⟩, ⟨469, true, (208363/1000000)⟩, ⟨268, true, (207773/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 40, 98, 39, 99, 52, 93], ⟨167, true, (103963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [67, 15, 64, 101, 103, 97, 57], ⟨478, true, (124897/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [70, 94, 37, 20, 18, 101, 4], ⟨367, true, (14323/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [70, 94, 49, 95, 31, 63], ⟨78, true, (169409/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [71, 95, 50, 96, 31, 113, 42], ⟨237, true, (31221/200000)⟩⟩, ⟨.polynomial 41, [35, 94], ⟨259, true, (829/3125)⟩⟩, ⟨.polynomial 42, [66, 95], ⟨289, true, (18343/40000)⟩⟩, ⟨.polynomial 44, [66, 81], ⟨249, true, (114387/250000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (114387/250000)⟩, ⟨289, true, (18343/40000)⟩, ⟨259, true, (829/3125)⟩, ⟨237, true, (31221/200000)⟩, ⟨78, true, (169409/1000000)⟩, ⟨367, true, (14323/100000)⟩, ⟨478, true, (124897/1000000)⟩, ⟨167, true, (103963/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨249, true, (114387/250000)⟩, ⟨289, true, (18343/40000)⟩, ⟨259, true, (829/3125)⟩, ⟨237, true, (31221/200000)⟩, ⟨78, true, (169409/1000000)⟩, ⟨367, true, (14323/100000)⟩, ⟨478, true, (124897/1000000)⟩, ⟨167, true, (103963/1000000)⟩, ⟨127, true, (174347/500000)⟩, ⟨457, true, (57951/500000)⟩, ⟨67, true, (1602/15625)⟩, ⟨378, true, (11611/100000)⟩, ⟨156, true, (75201/500000)⟩, ⟨469, true, (208363/1000000)⟩, ⟨268, true, (207773/1000000)⟩, ⟨68, true, (174573/1000000)⟩, ⟨36, true, (158453/1000000)⟩, ⟨467, true, (4291/40000)⟩, ⟨246, true, (371581/1000000)⟩, ⟨689, true, (184599/500000)⟩, ⟨678, true, (13411/125000)⟩, ⟨579, true, (39559/250000)⟩, ⟨489, true, (155971/1000000)⟩, ⟨248, true, (153289/1000000)⟩, ⟨189, true, (66617/200000)⟩, ⟨123, true, (7189/20000)⟩, ⟨59, true, (177123/500000)⟩, ⟨14, true, (203837/500000)⟩, ⟨24, true, (344589/1000000)⟩, ⟨578, true, (96493/1000000)⟩, ⟨369, true, (196081/1000000)⟩, ⟨168, true, (25799/200000)⟩, ⟨256, true, (195841/1000000)⟩, ⟨57, true, (174853/1000000)⟩, ⟨46, true, (130577/1000000)⟩, ⟨38, true, (3053/25000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 28, 30, 31, 35, 38, 39, 41, 43, 44, 45, 50, 51, 52, 57, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 45, [10, 20], ⟨89, true, (358333/500000)⟩⟩, ⟨.polynomial 46, [18, 8], ⟨124, true, (89761/125000)⟩⟩, ⟨.polynomial 47, [18, 82, 32], ⟨39, true, (223767/500000)⟩⟩, ⟨.polynomial 0, [37, 83, 16], ⟨49, true, (21597/50000)⟩⟩, ⟨.polynomial 66, [37, 8, 33], ⟨58, true, (88151/200000)⟩⟩, ⟨.polynomial 48, [86, 15, 12], ⟨17, true, (299491/1000000)⟩⟩, ⟨.polynomial 67, [87, 21, 37], ⟨18, true, (49571/125000)⟩⟩, ⟨.polynomial 49, [10, 84, 77], ⟨235, true, (68421/200000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (68421/200000)⟩, ⟨18, true, (49571/125000)⟩, ⟨17, true, (299491/1000000)⟩, ⟨58, true, (88151/200000)⟩, ⟨49, true, (21597/50000)⟩, ⟨39, true, (223767/500000)⟩, ⟨124, true, (89761/125000)⟩, ⟨89, true, (358333/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 50, [86, 85, 17], ⟨245, true, (150951/500000)⟩⟩, ⟨.polynomial 68, [41, 85, 21], ⟨125, true, (439243/1000000)⟩⟩, ⟨.polynomial 1, [86, 24, 41], ⟨128, true, (53721/125000)⟩⟩, ⟨.polynomial 52, [81, 79, 32], ⟨359, true, (86059/250000)⟩⟩, ⟨.polynomial 53, [23, 80, 73], ⟨389, true, (30211/100000)⟩⟩, ⟨.polynomial 69, [30, 19, 33], ⟨468, true, (16973/50000)⟩⟩, ⟨.polynomial 2, [102, 40, 100, 99, 70], ⟨25, true, (7647/31250)⟩⟩, ⟨.polynomial 3, [103, 14, 101, 50, 71], ⟨28, true, (30619/250000)⟩⟩]
def state41 : List Endpoint := [⟨28, true, (30619/250000)⟩, ⟨25, true, (7647/31250)⟩, ⟨468, true, (16973/50000)⟩, ⟨389, true, (30211/100000)⟩, ⟨359, true, (86059/250000)⟩, ⟨128, true, (53721/125000)⟩, ⟨125, true, (439243/1000000)⟩, ⟨245, true, (150951/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [101, 96, 13, 98, 67], ⟨36, true, (158517/1000000)⟩⟩, ⟨.polynomial 5, [99, 16, 12, 97, 68], ⟨68, true, (43653/250000)⟩⟩, ⟨.polynomial 55, [43, 41, 97, 16, 63], ⟨234, true, (150699/1000000)⟩⟩, ⟨.polynomial 70, [47, 86, 46, 10, 68], ⟨45, true, (96943/500000)⟩⟩, ⟨.polynomial 7, [47, 98, 103, 18, 80], ⟨147, true, (169479/1000000)⟩⟩, ⟨.polynomial 8, [19, 90, 97, 94, 71], ⟨146, true, (36821/200000)⟩⟩, ⟨.polynomial 9, [12, 91, 98, 93, 72], ⟨156, true, (150449/1000000)⟩⟩, ⟨.polynomial 10, [48, 87, 98, 94, 70], ⟨139, true, (237787/1000000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (237787/1000000)⟩, ⟨156, true, (150449/1000000)⟩, ⟨146, true, (36821/200000)⟩, ⟨147, true, (169479/1000000)⟩, ⟨45, true, (96943/500000)⟩, ⟨234, true, (150699/1000000)⟩, ⟨68, true, (43653/250000)⟩, ⟨36, true, (158517/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 11, [22, 88, 99, 91, 71], ⟨149, true, (5047/40000)⟩⟩, ⟨.polynomial 12, [108, 33, 19, 103, 65], ⟨27, true, (158669/1000000)⟩⟩, ⟨.polynomial 13, [10, 13, 25, 105, 69], ⟨38, true, (30551/250000)⟩⟩, ⟨.polynomial 14, [20, 88, 26, 89, 64], ⟨78, true, (21189/125000)⟩⟩, ⟨.polynomial 15, [107, 52, 17, 15, 71], ⟨138, true, (189599/1000000)⟩⟩, ⟨.polynomial 57, [55, 51, 28, 94, 83], ⟨589, true, (151043/1000000)⟩⟩, ⟨.polynomial 16, [92, 26, 91, 57, 54, 113, 85], ⟨179, true, (7367/50000)⟩⟩, ⟨.polynomial 17, [56, 113, 100, 16, 107, 116, 84], ⟨236, true, (86747/500000)⟩⟩]
def state43 : List Endpoint := [⟨236, true, (86747/500000)⟩, ⟨179, true, (7367/50000)⟩, ⟨589, true, (151043/1000000)⟩, ⟨138, true, (189599/1000000)⟩, ⟨78, true, (21189/125000)⟩, ⟨38, true, (30551/250000)⟩, ⟨27, true, (158669/1000000)⟩, ⟨149, true, (5047/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 18, [23, 113, 99, 119, 30, 114, 79], ⟨46, true, (130587/1000000)⟩⟩, ⟨.polynomial 19, [24, 27, 100, 7, 23, 116, 82], ⟨57, true, (35033/200000)⟩⟩, ⟨.polynomial 58, [14, 108, 99, 121, 60, 52, 88], ⟨256, true, (49039/250000)⟩⟩, ⟨.polynomial 20, [117, 11, 115, 106, 61, 104, 92], ⟨569, true, (5259/31250)⟩⟩, ⟨.polynomial 59, [6, 119, 35, 45, 62, 42, 88], ⟨479, true, (2027/12500)⟩⟩, ⟨.polynomial 72, [62, 43, 8, 115, 116, 16, 82], ⟨347, true, (48399/500000)⟩⟩, ⟨.polynomial 73, [63, 59, 14, 115, 113, 108, 77], ⟨239, true, (9651/40000)⟩⟩, ⟨.polynomial 22, [12, 102, 26, 120, 38, 108, 95], ⟨168, true, (12903/100000)⟩⟩]
def state44 : List Endpoint := [⟨168, true, (12903/100000)⟩, ⟨239, true, (9651/40000)⟩, ⟨347, true, (48399/500000)⟩, ⟨479, true, (2027/12500)⟩, ⟨569, true, (5259/31250)⟩, ⟨256, true, (49039/250000)⟩, ⟨57, true, (35033/200000)⟩, ⟨46, true, (130587/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨168, true, (12903/100000)⟩, ⟨239, true, (9651/40000)⟩, ⟨347, true, (48399/500000)⟩, ⟨479, true, (2027/12500)⟩, ⟨569, true, (5259/31250)⟩, ⟨256, true, (49039/250000)⟩, ⟨57, true, (35033/200000)⟩, ⟨46, true, (130587/1000000)⟩, ⟨236, true, (86747/500000)⟩, ⟨179, true, (7367/50000)⟩, ⟨138, true, (189599/1000000)⟩, ⟨78, true, (21189/125000)⟩, ⟨38, true, (30551/250000)⟩, ⟨27, true, (158669/1000000)⟩, ⟨149, true, (5047/40000)⟩, ⟨156, true, (150449/1000000)⟩, ⟨146, true, (36821/200000)⟩, ⟨147, true, (169479/1000000)⟩, ⟨45, true, (96943/500000)⟩, ⟨234, true, (150699/1000000)⟩, ⟨68, true, (43653/250000)⟩, ⟨36, true, (158517/1000000)⟩, ⟨28, true, (30619/250000)⟩, ⟨468, true, (16973/50000)⟩, ⟨389, true, (30211/100000)⟩, ⟨359, true, (86059/250000)⟩, ⟨245, true, (150951/500000)⟩, ⟨235, true, (68421/200000)⟩, ⟨124, true, (89761/125000)⟩, ⟨89, true, (358333/500000)⟩, ⟨249, true, (114387/250000)⟩, ⟨289, true, (18343/40000)⟩, ⟨259, true, (829/3125)⟩, ⟨367, true, (14323/100000)⟩, ⟨478, true, (124897/1000000)⟩, ⟨127, true, (174347/500000)⟩, ⟨457, true, (57951/500000)⟩, ⟨378, true, (11611/100000)⟩, ⟨689, true, (184599/500000)⟩, ⟨123, true, (7189/20000)⟩, ⟨59, true, (177123/500000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨249, false, (1346197801/1600000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 38, 39, 40, 41, 42, 45, 46, 48, 49, 51, 59, 65, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [39, 38, 10, 79, 84, 68, 50], ⟨369, true, (196581/1000000)⟩⟩, ⟨.polynomial 75, [19, 67, 71, 12, 41, 35, 60], ⟨578, true, (12087/125000)⟩⟩, ⟨.polynomial 24, [21, 69, 30, 39, 41, 36, 49], ⟨278, true, (163829/1000000)⟩⟩, ⟨.polynomial 25, [16, 91, 86], ⟨24, true, (344669/1000000)⟩⟩, ⟨.polynomial 26, [25, 89, 3], ⟨39, true, (224049/500000)⟩⟩, ⟨.polynomial 27, [12, 91, 21], ⟨14, true, (101923/250000)⟩⟩, ⟨.polynomial 29, [94, 17, 40], ⟨48, true, (387409/1000000)⟩⟩, ⟨.polynomial 30, [94, 93, 22], ⟨15, true, (336449/1000000)⟩⟩]
def state45 : List Endpoint := [⟨15, true, (336449/1000000)⟩, ⟨48, true, (387409/1000000)⟩, ⟨14, true, (101923/250000)⟩, ⟨39, true, (224049/500000)⟩, ⟨24, true, (344669/1000000)⟩, ⟨278, true, (163829/1000000)⟩, ⟨578, true, (12087/125000)⟩, ⟨369, true, (196581/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [95, 93, 12], ⟨59, true, (22143/62500)⟩⟩, ⟨.polynomial 61, [15, 20, 7], ⟨58, true, (441373/1000000)⟩⟩, ⟨.polynomial 32, [96, 30, 10], ⟨18, true, (198321/500000)⟩⟩, ⟨.polynomial 33, [19, 92, 85], ⟨123, true, (179747/500000)⟩⟩, ⟨.polynomial 62, [17, 93, 27], ⟨125, true, (87921/200000)⟩⟩, ⟨.polynomial 63, [95, 10, 11], ⟨258, true, (14141/40000)⟩⟩, ⟨.polynomial 64, [16, 87, 17], ⟨349, true, (175979/500000)⟩⟩, ⟨.polynomial 34, [32, 49, 82], ⟨148, true, (24211/62500)⟩⟩]
def state46 : List Endpoint := [⟨148, true, (24211/62500)⟩, ⟨349, true, (175979/500000)⟩, ⟨258, true, (14141/40000)⟩, ⟨125, true, (87921/200000)⟩, ⟨123, true, (179747/500000)⟩, ⟨18, true, (198321/500000)⟩, ⟨58, true, (441373/1000000)⟩, ⟨59, true, (22143/62500)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [83, 25, 82], ⟨189, true, (16667/50000)⟩⟩, ⟨.polynomial 36, [10, 82], ⟨248, true, (153467/1000000)⟩⟩, ⟨.polynomial 65, [53, 67], ⟨279, true, (591/3125)⟩⟩, ⟨.polynomial 40, [3, 61], ⟨489, true, (78051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [85, 103, 108, 33, 14, 48], ⟨147, true, (84741/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [86, 104, 109, 34, 13, 8, 93], ⟨157, true, (208737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [87, 105, 110, 35, 13, 54, 92], ⟨579, true, (2473/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [87, 102, 108, 115, 113, 50, 48], ⟨356, true, (197403/500000)⟩⟩]
def state47 : List Endpoint := [⟨356, true, (197403/500000)⟩, ⟨579, true, (2473/15625)⟩, ⟨157, true, (208737/1000000)⟩, ⟨147, true, (84741/500000)⟩, ⟨489, true, (78051/500000)⟩, ⟨279, true, (591/3125)⟩, ⟨248, true, (153467/1000000)⟩, ⟨189, true, (16667/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [88, 103, 109, 116, 42, 50, 94], ⟨456, true, (77511/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [88, 27, 113, 114, 112, 1, 0], ⟨567, true, (145153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 100, 112, 47, 37, 63, 93], ⟨678, true, (21463/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [89, 101, 113, 48, 56, 51, 10], ⟨689, true, (369329/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [86, 43, 114, 115, 24, 54, 56], ⟨246, true, (5807/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [87, 44, 115, 116, 117, 65, 8], ⟨467, true, (107281/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [86, 34, 115, 117, 120, 25], ⟨36, true, (79301/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [87, 35, 116, 118, 21, 60], ⟨68, true, (34941/200000)⟩⟩]
def state48 : List Endpoint := [⟨68, true, (34941/200000)⟩, ⟨36, true, (79301/500000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨246, true, (5807/15625)⟩, ⟨689, true, (369329/1000000)⟩, ⟨678, true, (21463/200000)⟩, ⟨567, true, (145153/1000000)⟩, ⟨456, true, (77511/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [88, 36, 117, 119, 54, 18, 63], ⟨268, true, (208037/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 107, 114, 41, 63, 18, 47], ⟨469, true, (26061/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [89, 108, 115, 42, 21, 110], ⟨156, true, (75251/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [88, 38, 16, 118, 119, 112, 59], ⟨378, true, (116113/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [87, 34, 33, 118, 128, 123, 4], ⟨67, true, (102543/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [86, 105, 116, 118, 121, 47, 61], ⟨368, true, (153729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [86, 104, 19, 35, 64, 109, 108], ⟨457, true, (23181/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [85, 42, 112, 41, 27, 67, 119], ⟨127, true, (69747/200000)⟩⟩]
def state49 : List Endpoint := [⟨127, true, (69747/200000)⟩, ⟨457, true, (23181/200000)⟩, ⟨368, true, (153729/1000000)⟩, ⟨67, true, (102543/1000000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨156, true, (75251/500000)⟩, ⟨469, true, (26061/125000)⟩, ⟨268, true, (208037/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨127, true, (69747/200000)⟩, ⟨457, true, (23181/200000)⟩, ⟨368, true, (153729/1000000)⟩, ⟨67, true, (102543/1000000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨156, true, (75251/500000)⟩, ⟨469, true, (26061/125000)⟩, ⟨268, true, (208037/1000000)⟩, ⟨68, true, (34941/200000)⟩, ⟨36, true, (79301/500000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨246, true, (5807/15625)⟩, ⟨689, true, (369329/1000000)⟩, ⟨678, true, (21463/200000)⟩, ⟨567, true, (145153/1000000)⟩, ⟨356, true, (197403/500000)⟩, ⟨579, true, (2473/15625)⟩, ⟨157, true, (208737/1000000)⟩, ⟨489, true, (78051/500000)⟩, ⟨248, true, (153467/1000000)⟩, ⟨189, true, (16667/50000)⟩, ⟨123, true, (179747/500000)⟩, ⟨18, true, (198321/500000)⟩, ⟨59, true, (22143/62500)⟩, ⟨14, true, (101923/250000)⟩, ⟨24, true, (344669/1000000)⟩, ⟨578, true, (12087/125000)⟩, ⟨369, true, (196581/1000000)⟩, ⟨168, true, (12903/100000)⟩, ⟨239, true, (9651/40000)⟩, ⟨347, true, (48399/500000)⟩, ⟨479, true, (2027/12500)⟩, ⟨256, true, (49039/250000)⟩, ⟨57, true, (35033/200000)⟩, ⟨46, true, (130587/1000000)⟩, ⟨179, true, (7367/50000)⟩, ⟨38, true, (30551/250000)⟩, ⟨146, true, (36821/200000)⟩, ⟨468, true, (16973/50000)⟩, ⟨124, true, (89761/125000)⟩, ⟨89, true, (358333/500000)⟩, ⟨367, true, (14323/100000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (52806835139/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 22, 23, 28, 29, 31, 34, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 52, 56, 63, 68, 69, 73, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 31, 73, 30, 74, 37, 68], ⟨167, true, (25991/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 15, 42, 76, 78, 72, 39], ⟨478, true, (124957/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 69, 28, 19, 17, 76, 4], ⟨367, true, (28661/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [46, 69, 38, 70, 25, 43], ⟨78, true, (169523/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [47, 70, 39, 71, 25, 88, 33], ⟨237, true, (39039/250000)⟩⟩, ⟨.polynomial 41, [28, 69], ⟨259, true, (265311/1000000)⟩⟩, ⟨.polynomial 42, [46, 70], ⟨289, true, (458703/1000000)⟩⟩, ⟨.polynomial 44, [46, 57], ⟨249, true, (91517/200000)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (91517/200000)⟩, ⟨289, true, (458703/1000000)⟩, ⟨259, true, (265311/1000000)⟩, ⟨237, true, (39039/250000)⟩, ⟨78, true, (169523/1000000)⟩, ⟨367, true, (28661/200000)⟩, ⟨478, true, (124957/1000000)⟩, ⟨167, true, (25991/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 45, [11, 21], ⟨89, true, (179177/250000)⟩⟩, ⟨.polynomial 46, [19, 8], ⟨124, true, (143619/200000)⟩⟩, ⟨.polynomial 47, [19, 95, 37], ⟨39, true, (448183/1000000)⟩⟩, ⟨.polynomial 0, [45, 96, 17], ⟨49, true, (17283/40000)⟩⟩, ⟨.polynomial 66, [45, 8, 38], ⟨58, true, (55173/125000)⟩⟩, ⟨.polynomial 48, [99, 16, 12], ⟨17, true, (299507/1000000)⟩⟩, ⟨.polynomial 67, [100, 22, 42], ⟨18, true, (79347/200000)⟩⟩, ⟨.polynomial 49, [10, 97, 90], ⟨235, true, (85539/250000)⟩⟩]
def state51 : List Endpoint := [⟨235, true, (85539/250000)⟩, ⟨18, true, (79347/200000)⟩, ⟨17, true, (299507/1000000)⟩, ⟨58, true, (55173/125000)⟩, ⟨49, true, (17283/40000)⟩, ⟨39, true, (448183/1000000)⟩, ⟨124, true, (143619/200000)⟩, ⟨89, true, (179177/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 50, [99, 98, 17], ⟨245, true, (60381/200000)⟩⟩, ⟨.polynomial 68, [49, 98, 22], ⟨125, true, (219829/500000)⟩⟩, ⟨.polynomial 1, [99, 25, 46], ⟨128, true, (430067/1000000)⟩⟩, ⟨.polynomial 52, [94, 92, 35], ⟨359, true, (21517/62500)⟩⟩, ⟨.polynomial 53, [24, 93, 86], ⟨389, true, (302113/1000000)⟩⟩, ⟨.polynomial 69, [31, 19, 34], ⟨468, true, (339553/1000000)⟩⟩, ⟨.polynomial 2, [115, 45, 113, 112, 83], ⟨25, true, (244709/1000000)⟩⟩, ⟨.polynomial 3, [116, 14, 114, 59, 84], ⟨28, true, (122509/1000000)⟩⟩]
def state52 : List Endpoint := [⟨28, true, (122509/1000000)⟩, ⟨25, true, (244709/1000000)⟩, ⟨468, true, (339553/1000000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨359, true, (21517/62500)⟩, ⟨128, true, (430067/1000000)⟩, ⟨125, true, (219829/500000)⟩, ⟨245, true, (60381/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 4, [114, 109, 13, 111, 80], ⟨36, true, (31723/200000)⟩⟩, ⟨.polynomial 5, [112, 16, 12, 110, 81], ⟨68, true, (174713/1000000)⟩⟩, ⟨.polynomial 55, [47, 45, 110, 16, 77], ⟨234, true, (150787/1000000)⟩⟩, ⟨.polynomial 70, [52, 99, 51, 10, 81], ⟨45, true, (96953/500000)⟩⟩, ⟨.polynomial 7, [52, 111, 116, 18, 93], ⟨147, true, (169483/1000000)⟩⟩, ⟨.polynomial 8, [19, 103, 110, 107, 84], ⟨146, true, (92053/500000)⟩⟩, ⟨.polynomial 9, [12, 104, 111, 106, 85], ⟨156, true, (15051/100000)⟩⟩, ⟨.polynomial 10, [52, 100, 111, 107, 84], ⟨139, true, (7431/31250)⟩⟩]
def state53 : List Endpoint := [⟨139, true, (7431/31250)⟩, ⟨156, true, (15051/100000)⟩, ⟨146, true, (92053/500000)⟩, ⟨147, true, (169483/1000000)⟩, ⟨45, true, (96953/500000)⟩, ⟨234, true, (150787/1000000)⟩, ⟨68, true, (174713/1000000)⟩, ⟨36, true, (31723/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨139, true, (7431/31250)⟩, ⟨156, true, (15051/100000)⟩, ⟨146, true, (92053/500000)⟩, ⟨147, true, (169483/1000000)⟩, ⟨45, true, (96953/500000)⟩, ⟨234, true, (150787/1000000)⟩, ⟨68, true, (174713/1000000)⟩, ⟨36, true, (31723/200000)⟩, ⟨28, true, (122509/1000000)⟩, ⟨25, true, (244709/1000000)⟩, ⟨468, true, (339553/1000000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨359, true, (21517/62500)⟩, ⟨128, true, (430067/1000000)⟩, ⟨125, true, (219829/500000)⟩, ⟨245, true, (60381/200000)⟩, ⟨235, true, (85539/250000)⟩, ⟨18, true, (79347/200000)⟩, ⟨17, true, (299507/1000000)⟩, ⟨49, true, (17283/40000)⟩, ⟨124, true, (143619/200000)⟩, ⟨89, true, (179177/250000)⟩, ⟨249, true, (91517/200000)⟩, ⟨289, true, (458703/1000000)⟩, ⟨259, true, (265311/1000000)⟩, ⟨367, true, (28661/200000)⟩, ⟨478, true, (124957/1000000)⟩, ⟨167, true, (25991/250000)⟩, ⟨127, true, (69747/200000)⟩, ⟨457, true, (23181/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨246, true, (5807/15625)⟩, ⟨689, true, (369329/1000000)⟩, ⟨579, true, (2473/15625)⟩, ⟨489, true, (78051/500000)⟩, ⟨189, true, (16667/50000)⟩, ⟨123, true, (179747/500000)⟩, ⟨59, true, (22143/62500)⟩, ⟨14, true, (101923/250000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨157, false, (86987111931/200000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 36, 42, 43, 44, 48, 50, 52, 53, 55, 56, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 11, [20, 67, 77, 70, 51], ⟨149, true, (3943/31250)⟩⟩, ⟨.polynomial 12, [86, 29, 19, 81, 45], ⟨27, true, (158683/1000000)⟩⟩, ⟨.polynomial 13, [10, 13, 23, 83, 49], ⟨38, true, (122221/1000000)⟩⟩, ⟨.polynomial 14, [20, 67, 24, 68, 44], ⟨78, true, (169543/1000000)⟩⟩, ⟨.polynomial 15, [85, 40, 17, 15, 51], ⟨138, true, (37947/200000)⟩⟩, ⟨.polynomial 57, [43, 40, 26, 73, 62], ⟨589, true, (151113/1000000)⟩⟩, ⟨.polynomial 16, [71, 25, 70, 45, 42, 91, 64], ⟨179, true, (147391/1000000)⟩⟩, ⟨.polynomial 17, [44, 91, 79, 16, 85, 94, 63], ⟨236, true, (173501/1000000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (173501/1000000)⟩, ⟨179, true, (147391/1000000)⟩, ⟨589, true, (151113/1000000)⟩, ⟨138, true, (37947/200000)⟩, ⟨78, true, (169543/1000000)⟩, ⟨38, true, (122221/1000000)⟩, ⟨27, true, (158683/1000000)⟩, ⟨149, true, (3943/31250)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 18, [23, 91, 78, 97, 28, 92, 59], ⟨46, true, (32647/250000)⟩⟩, ⟨.polynomial 19, [24, 27, 79, 7, 23, 94, 61], ⟨57, true, (87609/500000)⟩⟩, ⟨.polynomial 58, [14, 86, 78, 99, 48, 42, 67], ⟨256, true, (196207/1000000)⟩⟩, ⟨.polynomial 20, [95, 11, 93, 85, 49, 83, 71], ⟨569, true, (33659/200000)⟩⟩, ⟨.polynomial 59, [6, 97, 33, 41, 50, 38, 67], ⟨479, true, (81103/500000)⟩⟩, ⟨.polynomial 72, [50, 39, 8, 93, 94, 16, 62], ⟨347, true, (6053/62500)⟩⟩, ⟨.polynomial 73, [51, 48, 14, 93, 91, 87, 57], ⟨239, true, (241321/1000000)⟩⟩, ⟨.polynomial 22, [12, 81, 26, 98, 36, 87, 74], ⟨168, true, (129037/1000000)⟩⟩]
def state55 : List Endpoint := [⟨168, true, (129037/1000000)⟩, ⟨239, true, (241321/1000000)⟩, ⟨347, true, (6053/62500)⟩, ⟨479, true, (81103/500000)⟩, ⟨569, true, (33659/200000)⟩, ⟨256, true, (196207/1000000)⟩, ⟨57, true, (87609/500000)⟩, ⟨46, true, (32647/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 74, [53, 49, 11, 92, 97, 82, 65], ⟨369, true, (7867/40000)⟩⟩, ⟨.polynomial 75, [21, 81, 85, 13, 55, 43, 74], ⟨578, true, (48367/500000)⟩⟩, ⟨.polynomial 24, [23, 83, 38, 48, 55, 44, 64], ⟨278, true, (163873/1000000)⟩⟩, ⟨.polynomial 25, [17, 104, 99], ⟨24, true, (344683/1000000)⟩⟩, ⟨.polynomial 26, [27, 102, 3], ⟨39, true, (44829/100000)⟩⟩, ⟨.polynomial 27, [12, 104, 23], ⟨14, true, (203847/500000)⟩⟩, ⟨.polynomial 29, [107, 18, 48], ⟨48, true, (31/80)⟩⟩, ⟨.polynomial 30, [107, 106, 24], ⟨15, true, (33651/100000)⟩⟩]
def state56 : List Endpoint := [⟨15, true, (33651/100000)⟩, ⟨48, true, (31/80)⟩, ⟨14, true, (203847/500000)⟩, ⟨39, true, (44829/100000)⟩, ⟨24, true, (344683/1000000)⟩, ⟨278, true, (163873/1000000)⟩, ⟨578, true, (48367/500000)⟩, ⟨369, true, (7867/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 31, [108, 106, 12], ⟨59, true, (70859/200000)⟩⟩, ⟨.polynomial 61, [15, 21, 7], ⟨58, true, (88299/200000)⟩⟩, ⟨.polynomial 32, [109, 32, 10], ⟨18, true, (1587/4000)⟩⟩, ⟨.polynomial 33, [19, 105, 99], ⟨123, true, (359501/1000000)⟩⟩, ⟨.polynomial 62, [17, 106, 29], ⟨125, true, (439717/1000000)⟩⟩, ⟨.polynomial 63, [108, 10, 11], ⟨258, true, (353607/1000000)⟩⟩, ⟨.polynomial 64, [16, 101, 17], ⟨349, true, (176027/500000)⟩⟩, ⟨.polynomial 34, [34, 57, 96], ⟨148, true, (4843/12500)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (4843/12500)⟩, ⟨349, true, (176027/500000)⟩, ⟨258, true, (353607/1000000)⟩, ⟨125, true, (439717/1000000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨18, true, (1587/4000)⟩, ⟨58, true, (88299/200000)⟩, ⟨59, true, (70859/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 35, [97, 25, 96], ⟨189, true, (333391/1000000)⟩⟩, ⟨.polynomial 36, [10, 96], ⟨248, true, (153503/1000000)⟩⟩, ⟨.polynomial 40, [2, 75], ⟨489, true, (4879/31250)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [98, 115, 120, 33, 11, 6, 105], ⟨157, true, (208763/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [99, 116, 121, 34, 11, 60, 104], ⟨579, true, (158277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [99, 113, 119, 126, 124, 53, 49], ⟨356, true, (394843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [100, 114, 120, 127, 42, 53, 106], ⟨456, true, (155027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [100, 25, 124, 125, 123, 1, 0], ⟨567, true, (72579/500000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (72579/500000)⟩, ⟨456, true, (155027/1000000)⟩, ⟨356, true, (394843/1000000)⟩, ⟨579, true, (158277/1000000)⟩, ⟨157, true, (208763/1000000)⟩, ⟨489, true, (4879/31250)⟩, ⟨248, true, (153503/1000000)⟩, ⟨189, true, (333391/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨567, true, (72579/500000)⟩, ⟨456, true, (155027/1000000)⟩, ⟨356, true, (394843/1000000)⟩, ⟨579, true, (158277/1000000)⟩, ⟨157, true, (208763/1000000)⟩, ⟨489, true, (4879/31250)⟩, ⟨248, true, (153503/1000000)⟩, ⟨189, true, (333391/1000000)⟩, ⟨349, true, (176027/500000)⟩, ⟨258, true, (353607/1000000)⟩, ⟨125, true, (439717/1000000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨18, true, (1587/4000)⟩, ⟨58, true, (88299/200000)⟩, ⟨59, true, (70859/200000)⟩, ⟨14, true, (203847/500000)⟩, ⟨39, true, (44829/100000)⟩, ⟨24, true, (344683/1000000)⟩, ⟨278, true, (163873/1000000)⟩, ⟨578, true, (48367/500000)⟩, ⟨369, true, (7867/40000)⟩, ⟨168, true, (129037/1000000)⟩, ⟨239, true, (241321/1000000)⟩, ⟨569, true, (33659/200000)⟩, ⟨256, true, (196207/1000000)⟩, ⟨57, true, (87609/500000)⟩, ⟨46, true, (32647/250000)⟩, ⟨236, true, (173501/1000000)⟩, ⟨179, true, (147391/1000000)⟩, ⟨138, true, (37947/200000)⟩, ⟨78, true, (169543/1000000)⟩, ⟨38, true, (122221/1000000)⟩, ⟨149, true, (3943/31250)⟩, ⟨156, true, (15051/100000)⟩, ⟨147, true, (169483/1000000)⟩, ⟨36, true, (31723/200000)⟩, ⟨28, true, (122509/1000000)⟩, ⟨468, true, (339553/1000000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨245, true, (60381/200000)⟩, ⟨124, true, (143619/200000)⟩, ⟨89, true, (179177/250000)⟩, ⟨249, true, (91517/200000)⟩, ⟨289, true, (458703/1000000)⟩, ⟨367, true, (28661/200000)⟩, ⟨167, true, (25991/250000)⟩, ⟨457, true, (23181/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨158, false, (40496669019/50000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨129, false, (468156494329/1000000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 41, 43, 47, 48, 50, 51, 55, 60, 61, 62, 63, 65, 67, 69, 70, 71, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [68, 80, 91, 35, 30, 47, 73], ⟨678, true, (2683/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 34, 92, 93, 18, 40, 41], ⟨246, true, (185829/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 25, 92, 94, 97, 18], ⟨36, true, (158631/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [65, 26, 93, 95, 16, 44], ⟨68, true, (17473/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [66, 27, 94, 96, 40, 13, 47], ⟨268, true, (52023/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 85, 91, 32, 47, 13, 37], ⟨469, true, (208509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [67, 86, 92, 33, 16, 88], ⟨156, true, (150519/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [65, 26, 25, 94, 104, 99, 3], ⟨67, true, (51273/500000)⟩⟩]
def state59 : List Endpoint := [⟨67, true, (51273/500000)⟩, ⟨156, true, (150519/1000000)⟩, ⟨469, true, (208509/1000000)⟩, ⟨268, true, (52023/250000)⟩, ⟨68, true, (17473/100000)⟩, ⟨36, true, (158631/1000000)⟩, ⟨246, true, (185829/500000)⟩, ⟨678, true, (2683/25000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [64, 82, 92, 94, 97, 37, 46], ⟨368, true, (153757/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [58, 9, 53, 90, 92, 86, 46], ⟨478, true, (124969/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [61, 83, 29, 14, 12, 90, 1], ⟨367, true, (143319/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [61, 83, 39, 84, 23, 52], ⟨78, true, (84773/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [62, 84, 40, 85, 23, 101, 34], ⟨237, true, (39041/250000)⟩⟩, ⟨.polynomial 45, [5, 12], ⟨89, true, (179179/250000)⟩⟩, ⟨.polynomial 47, [11, 104, 34], ⟨39, true, (224153/500000)⟩⟩, ⟨.polynomial 0, [41, 105, 9], ⟨49, true, (432097/1000000)⟩⟩]
def state60 : List Endpoint := [⟨49, true, (432097/1000000)⟩, ⟨39, true, (224153/500000)⟩, ⟨89, true, (179179/250000)⟩, ⟨237, true, (39041/250000)⟩, ⟨78, true, (84773/500000)⟩, ⟨367, true, (143319/1000000)⟩, ⟨478, true, (124969/1000000)⟩, ⟨368, true, (153757/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨49, true, (432097/1000000)⟩, ⟨39, true, (224153/500000)⟩, ⟨89, true, (179179/250000)⟩, ⟨237, true, (39041/250000)⟩, ⟨78, true, (84773/500000)⟩, ⟨367, true, (143319/1000000)⟩, ⟨478, true, (124969/1000000)⟩, ⟨67, true, (51273/500000)⟩, ⟨156, true, (150519/1000000)⟩, ⟨268, true, (52023/250000)⟩, ⟨68, true, (17473/100000)⟩, ⟨246, true, (185829/500000)⟩, ⟨678, true, (2683/25000)⟩, ⟨456, true, (155027/1000000)⟩, ⟨579, true, (158277/1000000)⟩, ⟨489, true, (4879/31250)⟩, ⟨248, true, (153503/1000000)⟩, ⟨189, true, (333391/1000000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨59, true, (70859/200000)⟩, ⟨14, true, (203847/500000)⟩, ⟨24, true, (344683/1000000)⟩, ⟨578, true, (48367/500000)⟩, ⟨168, true, (129037/1000000)⟩, ⟨256, true, (196207/1000000)⟩, ⟨57, true, (87609/500000)⟩, ⟨38, true, (122221/1000000)⟩, ⟨147, true, (169483/1000000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨245, true, (60381/200000)⟩, ⟨124, true, (143619/200000)⟩, ⟨167, true, (25991/250000)⟩, ⟨457, true, (23181/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨289, false, (33927167619/40000000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨125, false, (205012846751/250000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨15, false, (64719326859/100000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨48, false, (185049/250000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 23, 27, 30, 31, 33, 35, 37, 40, 41, 47, 50, 54, 55, 56, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [25, 4, 22], ⟨58, true, (220749/500000)⟩⟩, ⟨.polynomial 48, [76, 8, 32], ⟨17, true, (29951/100000)⟩⟩, ⟨.polynomial 67, [77, 12, 25], ⟨18, true, (396767/1000000)⟩⟩, ⟨.polynomial 49, [6, 74, 68], ⟨235, true, (85541/250000)⟩⟩, ⟨.polynomial 68, [28, 74, 12], ⟨125, true, (219863/500000)⟩⟩, ⟨.polynomial 1, [75, 14, 28], ⟨128, true, (430129/1000000)⟩⟩, ⟨.polynomial 52, [71, 69, 20], ⟨359, true, (344277/1000000)⟩⟩, ⟨.polynomial 69, [41, 13, 19], ⟨468, true, (33957/100000)⟩⟩]
def state61 : List Endpoint := [⟨468, true, (33957/100000)⟩, ⟨359, true, (344277/1000000)⟩, ⟨128, true, (430129/1000000)⟩, ⟨125, true, (219863/500000)⟩, ⟨235, true, (85541/250000)⟩, ⟨18, true, (396767/1000000)⟩, ⟨17, true, (29951/100000)⟩, ⟨58, true, (220749/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 2, [90, 27, 88, 87, 59], ⟨25, true, (24471/100000)⟩⟩, ⟨.polynomial 3, [91, 11, 89, 35, 60], ⟨28, true, (30629/250000)⟩⟩, ⟨.polynomial 4, [89, 84, 11, 86, 56], ⟨36, true, (158633/1000000)⟩⟩, ⟨.polynomial 5, [87, 13, 10, 85, 57], ⟨68, true, (174731/1000000)⟩⟩, ⟨.polynomial 55, [30, 28, 85, 42, 53], ⟨234, true, (37701/250000)⟩⟩, ⟨.polynomial 70, [34, 75, 33, 42, 57], ⟨45, true, (193909/1000000)⟩⟩, ⟨.polynomial 9, [9, 78, 84, 80, 59], ⟨156, true, (3763/25000)⟩⟩, ⟨.polynomial 10, [33, 74, 84, 81, 58], ⟨139, true, (237793/1000000)⟩⟩]
def state62 : List Endpoint := [⟨139, true, (237793/1000000)⟩, ⟨156, true, (3763/25000)⟩, ⟨45, true, (193909/1000000)⟩, ⟨234, true, (37701/250000)⟩, ⟨68, true, (174731/1000000)⟩, ⟨36, true, (158633/1000000)⟩, ⟨28, true, (30629/250000)⟩, ⟨25, true, (24471/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 13, [6, 44, 18, 89, 56], ⟨38, true, (7639/62500)⟩⟩, ⟨.polynomial 14, [14, 73, 19, 74, 53], ⟨78, true, (169549/1000000)⟩⟩, ⟨.polynomial 15, [91, 35, 12, 46, 58], ⟨138, true, (94881/500000)⟩⟩, ⟨.polynomial 57, [38, 34, 21, 79, 68], ⟨589, true, (151127/1000000)⟩⟩, ⟨.polynomial 16, [77, 20, 76, 40, 37, 97, 70], ⟨179, true, (147401/1000000)⟩⟩, ⟨.polynomial 17, [39, 97, 85, 12, 91, 100, 69], ⟨236, true, (86751/500000)⟩⟩, ⟨.polynomial 58, [8, 90, 82, 103, 41, 33, 71], ⟨256, true, (39243/200000)⟩⟩, ⟨.polynomial 20, [99, 7, 97, 89, 42, 87, 75], ⟨569, true, (21037/125000)⟩⟩]
def state63 : List Endpoint := [⟨569, true, (21037/125000)⟩, ⟨256, true, (39243/200000)⟩, ⟨236, true, (86751/500000)⟩, ⟨179, true, (147401/1000000)⟩, ⟨589, true, (151127/1000000)⟩, ⟨138, true, (94881/500000)⟩, ⟨78, true, (169549/1000000)⟩, ⟨38, true, (7639/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨569, true, (21037/125000)⟩, ⟨256, true, (39243/200000)⟩, ⟨236, true, (86751/500000)⟩, ⟨179, true, (147401/1000000)⟩, ⟨589, true, (151127/1000000)⟩, ⟨138, true, (94881/500000)⟩, ⟨78, true, (169549/1000000)⟩, ⟨38, true, (7639/62500)⟩, ⟨156, true, (3763/25000)⟩, ⟨45, true, (193909/1000000)⟩, ⟨234, true, (37701/250000)⟩, ⟨68, true, (174731/1000000)⟩, ⟨36, true, (158633/1000000)⟩, ⟨468, true, (33957/100000)⟩, ⟨359, true, (344277/1000000)⟩, ⟨235, true, (85541/250000)⟩, ⟨17, true, (29951/100000)⟩, ⟨89, true, (179179/250000)⟩, ⟨367, true, (143319/1000000)⟩, ⟨478, true, (124969/1000000)⟩, ⟨67, true, (51273/500000)⟩, ⟨456, true, (155027/1000000)⟩, ⟨123, true, (359501/1000000)⟩, ⟨59, true, (70859/200000)⟩, ⟨147, true, (169483/1000000)⟩, ⟨389, true, (302113/1000000)⟩, ⟨245, true, (60381/200000)⟩, ⟨124, true, (143619/200000)⟩, ⟨457, true, (23181/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨123, false, (629488656299/1000000000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨58, false, (435847123083/500000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨39, false, (32894903623/40000000000)⟩, ⟨13, false, (64719326859/100000000000)⟩, ⟨34, false, (202503257541/250000000000)⟩, ⟨29, false, (464511906933/1000000000000)⟩, ⟨24, false, (154437439017/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (9048445191/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (45715466679/200000000000)⟩, ⟨35, true, (9425054107/15625000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 20, 22, 26, 29, 30, 31, 37, 42, 43, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [4, 69, 17, 28, 23, 19, 41], ⟨479, true, (81107/500000)⟩⟩, ⟨.polynomial 72, [23, 20, 6, 65, 66, 25, 37], ⟨347, true, (96857/1000000)⟩⟩, ⟨.polynomial 22, [9, 52, 27, 69, 19, 58, 45], ⟨168, true, (64519/500000)⟩⟩, ⟨.polynomial 75, [12, 51, 55, 9, 26, 22, 45], ⟨578, true, (48371/500000)⟩⟩, ⟨.polynomial 24, [14, 53, 31, 33, 26, 23, 39], ⟨278, true, (163881/1000000)⟩⟩, ⟨.polynomial 29, [74, 11, 24], ⟨48, true, (193759/500000)⟩⟩, ⟨.polynomial 31, [74, 72, 6], ⟨59, true, (44287/125000)⟩⟩, ⟨.polynomial 32, [74, 18, 4], ⟨18, true, (396769/1000000)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (396769/1000000)⟩, ⟨59, true, (44287/125000)⟩, ⟨48, true, (193759/500000)⟩, ⟨278, true, (163881/1000000)⟩, ⟨578, true, (48371/500000)⟩, ⟨168, true, (64519/500000)⟩, ⟨347, true, (96857/1000000)⟩, ⟨479, true, (81107/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 33, [10, 70, 64], ⟨123, true, (179751/500000)⟩⟩, ⟨.polynomial 62, [10, 71, 17], ⟨125, true, (87947/200000)⟩⟩, ⟨.polynomial 36, [4, 57], ⟨248, true, (153511/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 71, 77, 84, 82, 26, 25], ⟨356, true, (394849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [57, 10, 81, 82, 80, 0, 33], ⟨567, true, (145159/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 69, 80, 25, 19, 42, 62], ⟨678, true, (107321/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [53, 70, 76, 16, 4, 72], ⟨156, true, (150521/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [52, 11, 10, 78, 87, 8, 32], ⟨79, true, (553/1600)⟩⟩]
def state65 : List Endpoint := [⟨79, true, (553/1600)⟩, ⟨156, true, (150521/1000000)⟩, ⟨678, true, (107321/1000000)⟩, ⟨567, true, (145159/1000000)⟩, ⟨356, true, (394849/1000000)⟩, ⟨248, true, (153511/1000000)⟩, ⟨125, true, (87947/200000)⟩, ⟨123, true, (179751/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨79, true, (553/1600)⟩, ⟨156, true, (150521/1000000)⟩, ⟨678, true, (107321/1000000)⟩, ⟨567, true, (145159/1000000)⟩, ⟨248, true, (153511/1000000)⟩, ⟨123, true, (179751/500000)⟩, ⟨18, true, (396769/1000000)⟩, ⟨59, true, (44287/125000)⟩, ⟨168, true, (64519/500000)⟩, ⟨347, true, (96857/1000000)⟩, ⟨479, true, (81107/500000)⟩, ⟨569, true, (21037/125000)⟩, ⟨256, true, (39243/200000)⟩, ⟨179, true, (147401/1000000)⟩, ⟨45, true, (193909/1000000)⟩, ⟨468, true, (33957/100000)⟩, ⟨17, true, (29951/100000)⟩, ⟨89, true, (179179/250000)⟩, ⟨367, true, (143319/1000000)⟩, ⟨67, true, (51273/500000)⟩, ⟨245, true, (60381/200000)⟩, ⟨124, true, (143619/200000)⟩, ⟨378, true, (116113/1000000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨356, false, (717233/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨147, false, (379917/1000000)⟩, ⟨349, false, (772750975401/1000000000000)⟩, ⟨134, false, (868501/1000000)⟩, ⟨128, false, (404387530241/500000000000)⟩, ⟨258, false, (15923992547/20000000000)⟩, ⟨124, false, (868501/1000000)⟩, ⟨59, false, (308226615333/500000000000)⟩, ⟨49, false, (201767063953/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (131499/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 5, 7, 8, 9, 13, 14, 15, 16, 17, 19, 25, 29, 32, 33, 34, 36, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [27, 10, 40, 9, 5, 21, 45], ⟨127, true, (348743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [25, 4, 19, 43, 44, 39, 16], ⟨478, true, (124971/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,8, false⟩, [27, 36, 15, 37, 8, 19], ⟨78, true, (3391/20000)⟩⟩, ⟨.polynomial 45, [22, 5], ⟨89, true, (716717/1000000)⟩⟩, ⟨.polynomial 68, [16, 50, 5], ⟨125, true, (54967/125000)⟩⟩, ⟨.polynomial 69, [28, 3, 7], ⟨468, true, (339573/1000000)⟩⟩, ⟨.polynomial 55, [11, 10, 55, 27, 35], ⟨234, true, (18851/125000)⟩⟩, ⟨.polynomial 12, [60, 6, 23, 55, 33], ⟨27, true, (79343/500000)⟩⟩]
def state66 : List Endpoint := [⟨27, true, (79343/500000)⟩, ⟨234, true, (18851/125000)⟩, ⟨468, true, (339573/1000000)⟩, ⟨125, true, (54967/125000)⟩, ⟨89, true, (716717/1000000)⟩, ⟨78, true, (3391/20000)⟩, ⟨478, true, (124971/1000000)⟩, ⟨127, true, (348743/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 19, [28, 24, 47, 0, 3, 61, 39], ⟨57, true, (43807/250000)⟩⟩, ⟨.polynomial 75, [23, 43, 46, 6, 16, 7, 42], ⟨578, true, (96743/1000000)⟩⟩, ⟨.polynomial 24, [3, 45, 31, 32, 15, 8, 38], ⟨278, true, (163883/1000000)⟩⟩, ⟨.polynomial 61, [2, 8, 1], ⟨58, true, (441521/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [44, 23, 62, 64, 0, 8], ⟨68, true, (34947/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [43, 3, 2, 60, 68, 65, 0], ⟨67, true, (102547/1000000)⟩⟩, ⟨.polynomial 45, [0, 16], ⟨89, true, (358359/500000)⟩⟩, ⟨.polynomial 67, [66, 2, 23], ⟨18, true, (396773/1000000)⟩⟩]
def state67 : List Endpoint := [⟨18, true, (396773/1000000)⟩, ⟨89, true, (358359/500000)⟩, ⟨67, true, (102547/1000000)⟩, ⟨68, true, (34947/200000)⟩, ⟨58, true, (441521/1000000)⟩, ⟨278, true, (163883/1000000)⟩, ⟨578, true, (96743/1000000)⟩, ⟨57, true, (43807/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨18, true, (396773/1000000)⟩, ⟨89, true, (358359/500000)⟩, ⟨468, true, (339573/1000000)⟩, ⟨478, true, (124971/1000000)⟩, ⟨79, true, (553/1600)⟩, ⟨123, true, (179751/500000)⟩, ⟨59, true, (44287/125000)⟩, ⟨467, true, (107281/1000000)⟩, ⟨189, false, (15268936347/25000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 10, 14, 16, 21, 23, 39, 41, 50, 51, 52, 57, 58, 59, 60, 61, 62, 63, 65, 68, 69, 70, 72] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 14, [0, 9, 1, 10, 8], ⟨78, true, (169551/1000000)⟩⟩, ⟨.polynomial 29, [22, 0, 4], ⟨48, true, (193761/500000)⟩⟩]
def state68 : List Endpoint := [⟨48, true, (193761/500000)⟩, ⟨78, true, (169551/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-193761/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-358359/500000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-44287/125000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-179751/500000),[])]
def factor6 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-339573/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8]), ((-107281/1000000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-553/1600),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 5]), ((-135501/250000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (193761/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((193761/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (358359/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((358359/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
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
  · have he := hb (⟨468, true, (339573/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((339573/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨467, true, (107281/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)
    change (((107281/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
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
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨79, true, (553/1600)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((553/1600):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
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
  · have he := p.projected_budgets.2.t2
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
  · have he := p.lower_support_cost
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((12899/100000),(3189/8000)), ((38263/250000),(459571/1000000)), ((632799/1000000),(437007/500000)), ((632799/1000000),(108393/125000)), ((632799/1000000),(437007/500000)), ((632799/1000000),(108393/125000)), ((76271/500000),(74271/200000)), ((96723/250000),(609743/1000000)), ((19209/40000),(781069/1000000)), ((61073/125000),(671787/1000000)), ((822643/1000000),1), ((128981/1000000),(466747/1000000)), ((43503/250000),(58427/125000)), ((211371/250000),1)]

def box0 : Box := [((128311/1000000),(402977/1000000)), ((37657/250000),(115107/250000)), ((156017/250000),(874361/1000000)), ((515827/1000000),(868501/1000000)), ((286807/500000),(874361/1000000)), ((123977/200000),(868501/1000000)), ((151197/1000000),(373151/1000000)), ((76983/200000),(3827/6250)), ((434647/1000000),(390691/500000)), ((61073/125000),(673769/1000000)), ((411107/500000),1), ((257/2000),(234581/500000)), ((167167/1000000),(233957/500000)), ((422513/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(37657/250000)⟩, ⟨1,3,true,(515827/1000000)⟩, ⟨2,10,true,(411107/500000)⟩, ⟨2,13,true,(422513/500000)⟩, ⟨3,4,true,(286807/500000)⟩, ⟨3,12,false,(233957/500000)⟩, ⟨4,11,true,(257/2000)⟩, ⟨5,1,false,(115107/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((128311/1000000),(25131/62500)), ((37657/250000),(115107/250000)), ((156017/250000),(34973/40000)), ((616059/1000000),(868501/1000000)), ((286807/500000),(874361/1000000)), ((123977/200000),(868387/1000000)), ((151197/1000000),(373151/1000000)), ((385409/1000000),(12237/20000)), ((434647/1000000),(390691/500000)), ((61073/125000),(673769/1000000)), ((411107/500000),1), ((257/2000),(11711/25000)), ((167747/1000000),(233957/500000)), ((422513/500000),1)]
def cutGroup1 : List Cut := [⟨6,12,true,(167747/1000000)⟩, ⟨7,2,false,(34973/40000)⟩, ⟨8,5,false,(868387/1000000)⟩, ⟨9,11,false,(11711/25000)⟩, ⟨10,7,false,(12237/20000)⟩, ⟨11,3,true,(616059/1000000)⟩, ⟨12,0,false,(25131/62500)⟩, ⟨12,7,true,(385409/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128311/1000000),(25131/62500)), ((37657/250000),(115107/250000)), ((156017/250000),(34973/40000)), ((631801/1000000),(868387/1000000)), ((286807/500000),(874361/1000000)), ((123977/200000),(868387/1000000)), ((151593/1000000),(372009/1000000)), ((385409/1000000),(12237/20000)), ((46583/100000),(15627/20000)), ((61073/125000),(673537/1000000)), ((411107/500000),1), ((257/2000),(11711/25000)), ((167747/1000000),(233957/500000)), ((422513/500000),1)]
def cutGroup2 : List Cut := [⟨13,3,true,(631801/1000000)⟩, ⟨13,9,false,(673537/1000000)⟩, ⟨14,8,true,(112573/250000)⟩, ⟨15,6,true,(151593/1000000)⟩, ⟨16,6,false,(372009/1000000)⟩, ⟨17,8,false,(15627/20000)⟩, ⟨18,8,true,(46583/100000)⟩, ⟨19,3,false,(868387/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((64253/500000),(25131/62500)), ((37657/250000),(115107/250000)), ((624157/1000000),(437153/500000)), ((631801/1000000),(868377/1000000)), ((286807/500000),(437153/500000)), ((631801/1000000),(868377/1000000)), ((151593/1000000),(372009/1000000)), ((385409/1000000),(12237/20000)), ((46583/100000),(15627/20000)), ((61073/125000),(673537/1000000)), ((411107/500000),1), ((257/2000),(11711/25000)), ((167747/1000000),(233957/500000)), ((422513/500000),1)]
def cutGroup3 : List Cut := [⟨19,5,true,(631801/1000000)⟩, ⟨20,4,false,(34973/40000)⟩, ⟨21,0,true,(64253/500000)⟩, ⟨22,2,false,(437153/500000)⟩, ⟨23,4,false,(437153/500000)⟩, ⟨24,3,false,(868377/1000000)⟩, ⟨25,5,false,(868377/1000000)⟩, ⟨26,2,true,(624157/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((64253/500000),(25131/62500)), ((151953/1000000),(460313/1000000)), ((631801/1000000),(437153/500000)), ((631801/1000000),(868377/1000000)), ((631801/1000000),(437153/500000)), ((631801/1000000),(868377/1000000)), ((151593/1000000),(372009/1000000)), ((385409/1000000),(12237/20000)), ((46583/100000),(15627/20000)), ((61073/125000),(673537/1000000)), ((411199/500000),1), ((25749/200000),(11711/25000)), ((167747/1000000),(58471/125000)), ((845221/1000000),1)]
def cutGroup4 : List Cut := [⟨27,4,true,(631801/1000000)⟩, ⟨28,2,true,(631801/1000000)⟩, ⟨0,1,true,(151953/1000000)⟩, ⟨2,10,true,(411199/500000)⟩, ⟨2,13,true,(845221/1000000)⟩, ⟨3,12,false,(58471/125000)⟩, ⟨4,11,true,(25749/200000)⟩, ⟨5,1,false,(460313/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((64253/500000),(200097/500000)), ((151953/1000000),(460313/1000000)), ((631801/1000000),(437131/500000)), ((632343/1000000),(868377/1000000)), ((631801/1000000),(437153/500000)), ((631801/1000000),(13552/15625)), ((151593/1000000),(372009/1000000)), ((385981/1000000),(305281/500000)), ((46583/100000),(15627/20000)), ((61073/125000),(673537/1000000)), ((411199/500000),1), ((25749/200000),(46813/100000)), ((86667/500000),(58471/125000)), ((845221/1000000),1)]
def cutGroup5 : List Cut := [⟨6,12,true,(86667/500000)⟩, ⟨7,2,false,(437131/500000)⟩, ⟨8,5,false,(13552/15625)⟩, ⟨9,11,false,(46813/100000)⟩, ⟨10,7,false,(305281/500000)⟩, ⟨12,0,false,(200097/500000)⟩, ⟨12,7,true,(385981/1000000)⟩, ⟨13,3,true,(632343/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((64253/500000),(200097/500000)), ((151953/1000000),(460313/1000000)), ((631801/1000000),(437131/500000)), ((632343/1000000),(13552/15625)), ((631801/1000000),(437131/500000)), ((632343/1000000),(13552/15625)), ((15221/100000),(74373/200000)), ((385981/1000000),(305281/500000)), ((479399/1000000),(195323/250000)), ((61073/125000),(673009/1000000)), ((411199/500000),1), ((25749/200000),(46813/100000)), ((86667/500000),(58471/125000)), ((845221/1000000),1)]
def cutGroup6 : List Cut := [⟨13,9,false,(673009/1000000)⟩, ⟨14,8,true,(479399/1000000)⟩, ⟨15,6,true,(15221/100000)⟩, ⟨16,6,false,(74373/200000)⟩, ⟨17,8,false,(195323/250000)⟩, ⟨19,3,false,(13552/15625)⟩, ⟨19,5,true,(632343/1000000)⟩, ⟨20,4,false,(437131/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25757/200000),(200097/500000)), ((151953/1000000),(460313/1000000)), ((632343/1000000),(218521/250000)), ((632343/1000000),(433643/500000)), ((632343/1000000),(218521/250000)), ((632343/1000000),(433643/500000)), ((15221/100000),(74373/200000)), ((385981/1000000),(305281/500000)), ((479399/1000000),(195323/250000)), ((61073/125000),(673009/1000000)), ((411199/500000),1), ((25749/200000),(46813/100000)), ((86667/500000),(58471/125000)), ((845221/1000000),1)]
def cutGroup7 : List Cut := [⟨21,0,true,(128753/1000000)⟩, ⟨22,2,false,(218521/250000)⟩, ⟨23,4,false,(218521/250000)⟩, ⟨24,3,false,(433643/500000)⟩, ⟨25,5,false,(433643/500000)⟩, ⟨27,4,true,(632343/1000000)⟩, ⟨28,2,true,(632343/1000000)⟩, ⟨29,0,true,(25757/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25757/200000),(200097/500000)), ((38263/250000),(459571/1000000)), ((632343/1000000),(218509/250000)), ((632343/1000000),(433643/500000)), ((632343/1000000),(218521/250000)), ((632343/1000000),(433643/500000)), ((15221/100000),(74373/200000)), ((385981/1000000),(305281/500000)), ((479399/1000000),(195323/250000)), ((61073/125000),(673009/1000000)), ((822643/1000000),1), ((128981/1000000),(46813/100000)), ((43503/250000),(58427/125000)), ((211371/250000),1)]
def cutGroup8 : List Cut := [⟨0,1,true,(38263/250000)⟩, ⟨2,10,true,(822643/1000000)⟩, ⟨2,13,true,(211371/250000)⟩, ⟨3,12,false,(58427/125000)⟩, ⟨4,11,true,(128981/1000000)⟩, ⟨5,1,false,(459571/1000000)⟩, ⟨6,12,true,(43503/250000)⟩, ⟨7,2,false,(218509/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25757/200000),(3189/8000)), ((38263/250000),(459571/1000000)), ((632343/1000000),(218509/250000)), ((632799/1000000),(433643/500000)), ((632343/1000000),(218521/250000)), ((632343/1000000),(867157/1000000)), ((15221/100000),(74373/200000)), ((96723/250000),(609743/1000000)), ((19209/40000),(195323/250000)), ((61073/125000),(671787/1000000)), ((822643/1000000),1), ((128981/1000000),(466747/1000000)), ((43503/250000),(58427/125000)), ((211371/250000),1)]
def cutGroup9 : List Cut := [⟨8,5,false,(867157/1000000)⟩, ⟨9,11,false,(466747/1000000)⟩, ⟨10,7,false,(609743/1000000)⟩, ⟨12,0,false,(3189/8000)⟩, ⟨12,7,true,(96723/250000)⟩, ⟨13,3,true,(632799/1000000)⟩, ⟨13,9,false,(671787/1000000)⟩, ⟨14,8,true,(19209/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((12899/100000),(3189/8000)), ((38263/250000),(459571/1000000)), ((632343/1000000),(437007/500000)), ((632799/1000000),(867157/1000000)), ((632343/1000000),(218509/250000)), ((632799/1000000),(867157/1000000)), ((76271/500000),(74271/200000)), ((96723/250000),(609743/1000000)), ((19209/40000),(781069/1000000)), ((61073/125000),(671787/1000000)), ((822643/1000000),1), ((128981/1000000),(466747/1000000)), ((43503/250000),(58427/125000)), ((211371/250000),1)]
def cutGroup10 : List Cut := [⟨15,6,true,(76271/500000)⟩, ⟨16,6,false,(74271/200000)⟩, ⟨17,8,false,(781069/1000000)⟩, ⟨19,3,false,(867157/1000000)⟩, ⟨19,5,true,(632799/1000000)⟩, ⟨20,4,false,(218509/250000)⟩, ⟨21,0,true,(12899/100000)⟩, ⟨22,2,false,(437007/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,4,false,(437007/500000)⟩, ⟨24,3,false,(108393/125000)⟩, ⟨25,5,false,(108393/125000)⟩, ⟨27,4,true,(632799/1000000)⟩, ⟨28,2,true,(632799/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state68, e.Holds (areaVars W)) :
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
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  exact coordinate_bounds p hbox hs hstate68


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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-124177827933/500000000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((14032849977/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-86912573883/1000000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-17297158623/125000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((8173180919/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-23760886801/100000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-3796196003/25000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-13666471521/500000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-12192457521/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-65361/250000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((11739088569/200000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7420732119/62500000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-14359719591/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-5337593681/25000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((33418359179/500000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-5756034521/500000000000))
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

def seeds : List Endpoint := [⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨138, false, (613773178797/1000000000000)⟩, ⟨359, false, (350001/500000)⟩, ⟨135, false, (437007/500000)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨239, false, (360481/500000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨89, false, (108876775843/125000000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨35, false, (437007/500000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (7420732119/62500000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (38438578881/125000000000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (456635421853/1000000000000)⟩, ⟨249, true, (27717632901/62500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (13166435401/31250000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (352137461841/1000000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (37668349643/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((37668349643/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (201886246363/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((201886246363/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (1183/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((1183/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (613773178797/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((613773178797/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (350001/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((350001/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437007/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437007/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (95629424291/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((95629424291/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (108393/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((108393/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (5276528489/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((5276528489/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (11659343617/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((11659343617/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (201465609589/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((201465609589/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (785069752193/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((785069752193/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (102369095099/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((102369095099/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (5210528331/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((5210528331/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108393/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108393/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (543364578147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((543364578147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (360481/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((360481/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (39073617033/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((39073617033/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (108876775843/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((108876775843/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (30485437101/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((30485437101/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (435508933063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((435508933063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (161289232539/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((161289232539/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (195835297073/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((195835297073/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (738163/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((738163/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (41078346199/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((41078346199/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (161289232539/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((161289232539/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437007/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437007/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (404058582633/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((404058582633/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (740317141/1600000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((740317141/1600000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (613942745349/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((613942745349/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (7420732119/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7420732119/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16607/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16607/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (632799/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-632799/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (181906977513/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-181906977513/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (38438578881/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-38438578881/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (632799/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-632799/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (456635421853/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-456635421853/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (27717632901/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-27717632901/62500000000))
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
    floor_seed hs (0,5,8) false (13166435401/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-13166435401/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (352137461841/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-352137461841/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (124177827933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-124177827933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (632799/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-632799/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(-1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (1,[179, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(-1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (1,[179, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 7 9
def clause : Clause := [[(-1,[37, 269]), (-1,[379, 26]), (-1,[79, 236]), (1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(-1,[67, 139]), (1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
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
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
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
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (383161/250000)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (-1,[135, 269]), (1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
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
    ear_support_clause hs 2 3 4 9 1 true (331/1000) (603/1000) (38/125) (383161/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (331/1000) (27404626293/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,3,4) true (27404626293/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-27404626293/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (603/1000) (181906977513/500000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (181906977513/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-181906977513/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 67, 38], ⟨49, true, (304731/1000000)⟩⟩, ⟨.polynomial 1, [85, 73, 83, 82, 25], ⟨25, true, (246477/1000000)⟩⟩, ⟨.polynomial 2, [86, 67, 84, 81, 26], ⟨28, true, (110141/1000000)⟩⟩, ⟨.polynomial 3, [84, 70, 81, 77, 22], ⟨36, true, (75117/500000)⟩⟩, ⟨.polynomial 4, [78, 69, 77, 71, 23], ⟨68, true, (85061/500000)⟩⟩, ⟨.polynomial 5, [69, 55, 68, 57, 8], ⟨234, true, (138157/1000000)⟩⟩, ⟨.polynomial 6, [83, 66, 81, 67, 35], ⟨147, true, (147389/1000000)⟩⟩, ⟨.polynomial 7, [68, 53, 63, 59, 24], ⟨146, true, (197371/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, true, (197371/1000000)⟩, ⟨147, true, (147389/1000000)⟩, ⟨234, true, (138157/1000000)⟩, ⟨68, true, (85061/500000)⟩, ⟨36, true, (75117/500000)⟩, ⟨28, true, (110141/1000000)⟩, ⟨25, true, (246477/1000000)⟩, ⟨49, true, (304731/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 54, 64, 56, 25], ⟨156, true, (162061/1000000)⟩⟩, ⟨.polynomial 9, [73, 45, 63, 57, 21], ⟨139, true, (7727/31250)⟩⟩, ⟨.polynomial 10, [71, 46, 64, 52, 22], ⟨149, true, (124071/1000000)⟩⟩, ⟨.polynomial 11, [86, 66, 81, 71, 13], ⟨27, true, (68541/500000)⟩⟩, ⟨.polynomial 12, [9, 55, 77, 75, 20], ⟨38, true, (7053/62500)⟩⟩, ⟨.polynomial 13, [82, 43, 78, 45, 13], ⟨78, true, (7507/50000)⟩⟩, ⟨.polynomial 14, [96, 53, 86, 73, 36], ⟨259, true, (191077/1000000)⟩⟩, ⟨.polynomial 15, [47, 14, 45, 92, 46, 90, 38], ⟨179, true, (54347/500000)⟩⟩]
def state1 : List Endpoint := [⟨179, true, (54347/500000)⟩, ⟨259, true, (191077/1000000)⟩, ⟨78, true, (7507/50000)⟩, ⟨38, true, (7053/62500)⟩, ⟨27, true, (68541/500000)⟩, ⟨149, true, (124071/1000000)⟩, ⟨139, true, (7727/31250)⟩, ⟨156, true, (162061/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [80, 90, 62, 14, 72, 97, 37], ⟨236, true, (83483/500000)⟩⟩, ⟨.polynomial 17, [79, 88, 59, 100, 78, 91, 29], ⟨46, true, (6279/50000)⟩⟩, ⟨.polynomial 18, [80, 88, 60, 6, 76, 93, 32], ⟨57, true, (159743/1000000)⟩⟩, ⟨.polynomial 19, [3, 13, 63, 80, 9, 79, 32], ⟨137, true, (123013/1000000)⟩⟩, ⟨.polynomial 20, [52, 5, 50, 78, 51, 77, 31], ⟨179, true, (109779/1000000)⟩⟩, ⟨.polynomial 21, [101, 74, 65, 104, 87, 4, 45], ⟨267, true, (95341/1000000)⟩⟩, ⟨.polynomial 22, [96, 12, 89, 70, 94, 68, 47], ⟨569, true, (4177/25000)⟩⟩, ⟨.polynomial 23, [91, 13, 89, 69, 90, 3, 48], ⟨679, true, (93593/1000000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (93593/1000000)⟩, ⟨569, true, (4177/25000)⟩, ⟨267, true, (95341/1000000)⟩, ⟨179, true, (109779/1000000)⟩, ⟨137, true, (123013/1000000)⟩, ⟨57, true, (159743/1000000)⟩, ⟨46, true, (6279/50000)⟩, ⟨236, true, (83483/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 7, 78, 75, 83, 70, 38], ⟨369, true, (170391/1000000)⟩⟩, ⟨.polynomial 25, [12, 58, 68, 96, 90, 71, 49], ⟨168, true, (30729/250000)⟩⟩, ⟨.polynomial 26, [88, 59, 68, 79, 87, 3, 38], ⟨469, true, (188357/1000000)⟩⟩, ⟨.polynomial 27, [21, 59, 88, 72, 91, 64, 34], ⟨278, true, (11917/100000)⟩⟩, ⟨.polynomial 28, [16, 103, 88], ⟨24, true, (161541/500000)⟩⟩, ⟨.polynomial 29, [25, 96, 4], ⟨39, true, (3309/8000)⟩⟩, ⟨.polynomial 30, [12, 101, 22], ⟨14, true, (415951/1000000)⟩⟩, ⟨.polynomial 31, [13, 98, 4], ⟨49, true, (406937/1000000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (406937/1000000)⟩, ⟨14, true, (415951/1000000)⟩, ⟨39, true, (3309/8000)⟩, ⟨24, true, (161541/500000)⟩, ⟨278, true, (11917/100000)⟩, ⟨469, true, (188357/1000000)⟩, ⟨168, true, (30729/250000)⟩, ⟨369, true, (170391/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [107, 18, 69], ⟨48, true, (16807/50000)⟩⟩, ⟨.polynomial 33, [107, 104, 24], ⟨15, true, (348061/1000000)⟩⟩, ⟨.polynomial 34, [108, 101, 11], ⟨59, true, (8827/25000)⟩⟩, ⟨.polynomial 35, [106, 30, 9], ⟨18, true, (193019/500000)⟩⟩, ⟨.polynomial 36, [104, 103, 12], ⟨79, true, (279593/1000000)⟩⟩, ⟨.polynomial 37, [20, 93, 83], ⟨123, true, (176483/500000)⟩⟩, ⟨.polynomial 38, [94, 16, 72], ⟨127, true, (281341/1000000)⟩⟩, ⟨.polynomial 39, [32, 76, 71], ⟨148, true, (333389/1000000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (333389/1000000)⟩, ⟨127, true, (281341/1000000)⟩, ⟨123, true, (176483/500000)⟩, ⟨79, true, (279593/1000000)⟩, ⟨18, true, (193019/500000)⟩, ⟨59, true, (8827/25000)⟩, ⟨15, true, (348061/1000000)⟩, ⟨48, true, (16807/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [72, 19, 70], ⟨189, true, (295779/1000000)⟩⟩, ⟨.polynomial 41, [6, 69], ⟨259, true, (193383/1000000)⟩⟩, ⟨.polynomial 42, [5, 70], ⟨279, true, (76567/500000)⟩⟩, ⟨.polynomial 43, [5, 52], ⟨239, true, (48013/250000)⟩⟩, ⟨.polynomial 44, [4, 44], ⟨489, true, (5479/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [74, 105, 120, 33, 32, 108, 95], ⟨378, true, (48003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [75, 106, 121, 34, 15, 107], ⟨147, true, (33627/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [76, 107, 122, 35, 15, 106], ⟨479, true, (128821/1000000)⟩⟩]
def state5 : List Endpoint := [⟨479, true, (128821/1000000)⟩, ⟨147, true, (33627/200000)⟩, ⟨378, true, (48003/500000)⟩, ⟨489, true, (5479/40000)⟩, ⟨239, true, (48013/250000)⟩, ⟨279, true, (76567/500000)⟩, ⟨259, true, (193383/1000000)⟩, ⟨189, true, (295779/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨479, true, (128821/1000000)⟩, ⟨147, true, (33627/200000)⟩, ⟨378, true, (48003/500000)⟩, ⟨489, true, (5479/40000)⟩, ⟨239, true, (48013/250000)⟩, ⟨279, true, (76567/500000)⟩, ⟨259, true, (193383/1000000)⟩, ⟨189, true, (295779/1000000)⟩, ⟨127, true, (281341/1000000)⟩, ⟨123, true, (176483/500000)⟩, ⟨18, true, (193019/500000)⟩, ⟨59, true, (8827/25000)⟩, ⟨15, true, (348061/1000000)⟩, ⟨48, true, (16807/50000)⟩, ⟨14, true, (415951/1000000)⟩, ⟨39, true, (3309/8000)⟩, ⟨24, true, (161541/500000)⟩, ⟨278, true, (11917/100000)⟩, ⟨369, true, (170391/1000000)⟩, ⟨569, true, (4177/25000)⟩, ⟨57, true, (159743/1000000)⟩, ⟨46, true, (6279/50000)⟩, ⟨236, true, (83483/500000)⟩, ⟨78, true, (7507/50000)⟩, ⟨38, true, (7053/62500)⟩, ⟨27, true, (68541/500000)⟩, ⟨149, true, (124071/1000000)⟩, ⟨139, true, (7727/31250)⟩, ⟨156, true, (162061/1000000)⟩, ⟨146, true, (197371/1000000)⟩, ⟨234, true, (138157/1000000)⟩, ⟨68, true, (85061/500000)⟩, ⟨36, true, (75117/500000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨138, false, (613773178797/1000000000000)⟩, ⟨359, false, (350001/500000)⟩, ⟨135, false, (437007/500000)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨239, false, (360481/500000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨89, false, (108876775843/125000000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨35, false, (437007/500000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (456635421853/1000000000000)⟩, ⟨249, true, (27717632901/62500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 23, 25, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 119, 122, 123, 128, 129, 130, 131, 132] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [62, 86, 94, 25, 11, 6, 68], ⟨579, true, (73801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 76, 21, 96, 14, 79, 70], ⟨478, true, (118871/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 76, 94, 34, 25, 4, 66], ⟨678, true, (10167/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [57, 31, 95, 96, 97, 73, 4], ⟨467, true, (10383/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [56, 23, 95, 97, 100, 19], ⟨36, true, (39903/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [57, 24, 96, 98, 64, 42], ⟨356, false, (714157/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 80, 88, 28, 91, 83, 32], ⟨469, true, (207249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 8, 15, 93, 37, 86], ⟨347, true, (47327/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (47327/500000)⟩, ⟨469, true, (207249/1000000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨36, true, (39903/250000)⟩, ⟨467, true, (10383/100000)⟩, ⟨678, true, (10167/100000)⟩, ⟨478, true, (118871/1000000)⟩, ⟨579, true, (73801/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 8, 13, 94, 97, 86, 80], ⟨378, true, (28437/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [53, 75, 26, 92, 107, 102, 40], ⟨67, true, (20427/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [54, 76, 27, 93, 91, 77, 17], ⟨179, true, (27811/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [52, 74, 16, 28, 99, 80, 79], ⟨457, true, (113489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [51, 12, 85, 4, 111, 28, 109], ⟨27, true, (71991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [52, 13, 86, 5, 22, 100, 94], ⟨127, true, (341903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [53, 14, 87, 6, 88, 43, 79], ⟨167, true, (105687/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [48, 78, 4, 79, 24, 104, 19], ⟨237, true, (148399/1000000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (148399/1000000)⟩, ⟨167, true, (105687/1000000)⟩, ⟨127, true, (341903/1000000)⟩, ⟨27, true, (71991/500000)⟩, ⟨457, true, (113489/1000000)⟩, ⟨179, true, (27811/200000)⟩, ⟨67, true, (20427/200000)⟩, ⟨378, true, (28437/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [27, 77], ⟨259, true, (264753/1000000)⟩⟩, ⟨.polynomial 46, [107, 78], ⟨289, true, (445171/1000000)⟩⟩, ⟨.polynomial 47, [27, 60], ⟨239, true, (6139/25000)⟩⟩, ⟨.polynomial 48, [9, 16], ⟨89, true, (142131/200000)⟩⟩, ⟨.polynomial 49, [16, 5], ⟨124, true, (716367/1000000)⟩⟩, ⟨.polynomial 50, [8, 115, 107], ⟨24, true, (164991/500000)⟩⟩, ⟨.polynomial 51, [17, 113, 40], ⟨39, true, (423003/1000000)⟩⟩, ⟨.polynomial 0, [44, 114, 16], ⟨49, true, (425829/1000000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (425829/1000000)⟩, ⟨39, true, (423003/1000000)⟩, ⟨24, true, (164991/500000)⟩, ⟨124, true, (716367/1000000)⟩, ⟨89, true, (142131/200000)⟩, ⟨239, true, (6139/25000)⟩, ⟨289, true, (445171/1000000)⟩, ⟨259, true, (264753/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (425829/1000000)⟩, ⟨39, true, (423003/1000000)⟩, ⟨24, true, (164991/500000)⟩, ⟨124, true, (716367/1000000)⟩, ⟨89, true, (142131/200000)⟩, ⟨239, true, (6139/25000)⟩, ⟨289, true, (445171/1000000)⟩, ⟨259, true, (264753/1000000)⟩, ⟨237, true, (148399/1000000)⟩, ⟨167, true, (105687/1000000)⟩, ⟨127, true, (341903/1000000)⟩, ⟨457, true, (113489/1000000)⟩, ⟨179, true, (27811/200000)⟩, ⟨67, true, (20427/200000)⟩, ⟨378, true, (28437/250000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨478, true, (118871/1000000)⟩, ⟨579, true, (73801/500000)⟩, ⟨489, true, (5479/40000)⟩, ⟨123, true, (176483/500000)⟩, ⟨18, true, (193019/500000)⟩, ⟨59, true, (8827/25000)⟩, ⟨15, true, (348061/1000000)⟩, ⟨14, true, (415951/1000000)⟩, ⟨38, true, (7053/62500)⟩, ⟨139, true, (7727/31250)⟩, ⟨156, true, (162061/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨138, false, (613773178797/1000000000000)⟩, ⟨135, false, (437007/500000)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨239, false, (360481/500000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨89, false, (108876775843/125000000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (456635421853/1000000000000)⟩, ⟨249, true, (27717632901/62500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 22, 23, 27, 33, 34, 35, 36, 38, 48, 51, 52, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 52, [78, 13, 9], ⟨17, true, (150411/500000)⟩⟩, ⟨.polynomial 53, [9, 73, 65], ⟨235, true, (334399/1000000)⟩⟩, ⟨.polynomial 54, [77, 74, 13], ⟨245, true, (299489/1000000)⟩⟩, ⟨.polynomial 55, [67, 65, 20], ⟨359, true, (166801/500000)⟩⟩, ⟨.polynomial 56, [18, 66, 59], ⟨389, true, (74937/250000)⟩⟩, ⟨.polynomial 57, [61, 17, 60], ⟨189, true, (65011/200000)⟩⟩, ⟨.polynomial 1, [91, 27, 89, 88, 56], ⟨25, true, (254863/1000000)⟩⟩, ⟨.polynomial 2, [92, 11, 90, 31, 57], ⟨28, true, (118767/1000000)⟩⟩]
def state9 : List Endpoint := [⟨28, true, (118767/1000000)⟩, ⟨25, true, (254863/1000000)⟩, ⟨189, true, (65011/200000)⟩, ⟨389, true, (74937/250000)⟩, ⟨359, true, (166801/500000)⟩, ⟨245, true, (299489/1000000)⟩, ⟨235, true, (334399/1000000)⟩, ⟨17, true, (150411/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [90, 85, 9, 87, 53], ⟨36, true, (161043/1000000)⟩⟩, ⟨.polynomial 5, [28, 76, 85, 77, 39], ⟨234, true, (37341/250000)⟩⟩, ⟨.polynomial 58, [29, 5, 86, 35, 52], ⟨138, true, (35729/200000)⟩⟩, ⟨.polynomial 59, [13, 72, 34, 8, 51], ⟨45, true, (38843/200000)⟩⟩, ⟨.polynomial 6, [35, 87, 92, 15, 66], ⟨147, true, (171523/1000000)⟩⟩, ⟨.polynomial 60, [3, 0, 88, 81, 53], ⟨347, true, (97411/1000000)⟩⟩, ⟨.polynomial 7, [17, 77, 85, 82, 57], ⟨146, true, (100349/500000)⟩⟩, ⟨.polynomial 9, [34, 73, 85, 80, 53], ⟨139, true, (15979/62500)⟩⟩]
def state10 : List Endpoint := [⟨139, true, (15979/62500)⟩, ⟨146, true, (100349/500000)⟩, ⟨347, true, (97411/1000000)⟩, ⟨147, true, (171523/1000000)⟩, ⟨45, true, (38843/200000)⟩, ⟨138, true, (35729/200000)⟩, ⟨234, true, (37341/250000)⟩, ⟨36, true, (161043/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [19, 74, 86, 77, 54], ⟨149, true, (126611/1000000)⟩⟩, ⟨.polynomial 11, [97, 27, 16, 92, 46], ⟨27, true, (19737/125000)⟩⟩, ⟨.polynomial 12, [10, 13, 22, 94, 52], ⟨38, true, (30113/250000)⟩⟩, ⟨.polynomial 13, [39, 74, 23, 75, 46], ⟨78, true, (169227/1000000)⟩⟩, ⟨.polynomial 61, [41, 38, 24, 79, 68], ⟨589, true, (14611/100000)⟩⟩, ⟨.polynomial 15, [77, 21, 76, 44, 15, 101, 70], ⟨179, true, (147007/1000000)⟩⟩, ⟨.polynomial 16, [41, 101, 85, 15, 93, 104, 69], ⟨236, true, (178837/1000000)⟩⟩, ⟨.polynomial 17, [20, 101, 84, 107, 26, 102, 61], ⟨46, true, (130447/1000000)⟩⟩]
def state11 : List Endpoint := [⟨46, true, (130447/1000000)⟩, ⟨236, true, (178837/1000000)⟩, ⟨179, true, (147007/1000000)⟩, ⟨589, true, (14611/100000)⟩, ⟨78, true, (169227/1000000)⟩, ⟨38, true, (30113/250000)⟩, ⟨27, true, (19737/125000)⟩, ⟨149, true, (126611/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [21, 23, 85, 6, 97, 104, 64], ⟨57, true, (177061/1000000)⟩⟩, ⟨.polynomial 22, [104, 9, 102, 90, 46, 88, 76], ⟨569, true, (178969/1000000)⟩⟩, ⟨.polynomial 62, [5, 106, 30, 37, 47, 42, 72], ⟨479, true, (156381/1000000)⟩⟩, ⟨.polynomial 25, [8, 84, 22, 105, 31, 90, 77], ⟨168, true, (12801/100000)⟩⟩, ⟨.polynomial 63, [9, 6, 23, 27, 29, 84, 72], ⟨137, true, (84509/500000)⟩⟩, ⟨.polynomial 64, [27, 86, 94, 98, 48, 3, 67], ⟨369, true, (186969/1000000)⟩⟩, ⟨.polynomial 65, [18, 85, 89, 10, 51, 46, 78], ⟨578, true, (12091/125000)⟩⟩, ⟨.polynomial 27, [21, 87, 34, 45, 50, 47, 64], ⟨278, true, (79187/500000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (79187/500000)⟩, ⟨578, true, (12091/125000)⟩, ⟨369, true, (186969/1000000)⟩, ⟨137, true, (84509/500000)⟩, ⟨168, true, (12801/100000)⟩, ⟨479, true, (156381/1000000)⟩, ⟨569, true, (178969/1000000)⟩, ⟨57, true, (177061/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [14, 112, 107], ⟨24, true, (42987/125000)⟩⟩, ⟨.polynomial 29, [24, 110, 3], ⟨39, true, (110253/250000)⟩⟩, ⟨.polynomial 30, [10, 112, 19], ⟨14, true, (84829/200000)⟩⟩, ⟨.polynomial 34, [114, 112, 9], ⟨59, true, (364969/1000000)⟩⟩, ⟨.polynomial 66, [11, 16, 5], ⟨58, true, (55377/125000)⟩⟩, ⟨.polynomial 37, [14, 108, 100], ⟨123, true, (364837/1000000)⟩⟩, ⟨.polynomial 67, [110, 6, 7], ⟨258, true, (174051/500000)⟩⟩, ⟨.polynomial 39, [26, 55, 95], ⟨148, true, (191697/500000)⟩⟩]
def state13 : List Endpoint := [⟨148, true, (191697/500000)⟩, ⟨258, true, (174051/500000)⟩, ⟨123, true, (364837/1000000)⟩, ⟨58, true, (55377/125000)⟩, ⟨59, true, (364969/1000000)⟩, ⟨14, true, (84829/200000)⟩, ⟨39, true, (110253/250000)⟩, ⟨24, true, (42987/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [96, 18, 95], ⟨189, true, (333007/1000000)⟩⟩, ⟨.polynomial 68, [39, 82], ⟨234, true, (156783/1000000)⟩⟩, ⟨.polynomial 69, [52, 77], ⟨279, true, (186033/1000000)⟩⟩, ⟨.polynomial 44, [3, 70], ⟨489, true, (157519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [98, 119, 124, 26, 9, 47], ⟨147, true, (43191/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [99, 120, 125, 27, 9, 52, 104], ⟨579, true, (80107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [99, 115, 123, 130, 128, 44, 42], ⟨356, true, (393899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [99, 33, 127, 128, 69, 112, 108], ⟨157, true, (216331/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (216331/1000000)⟩, ⟨356, true, (393899/1000000)⟩, ⟨579, true, (80107/500000)⟩, ⟨147, true, (43191/250000)⟩, ⟨489, true, (157519/1000000)⟩, ⟨279, true, (186033/1000000)⟩, ⟨234, true, (156783/1000000)⟩, ⟨189, true, (333007/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨157, true, (216331/1000000)⟩, ⟨356, true, (393899/1000000)⟩, ⟨579, true, (80107/500000)⟩, ⟨147, true, (43191/250000)⟩, ⟨489, true, (157519/1000000)⟩, ⟨279, true, (186033/1000000)⟩, ⟨234, true, (156783/1000000)⟩, ⟨189, true, (333007/1000000)⟩, ⟨148, true, (191697/500000)⟩, ⟨258, true, (174051/500000)⟩, ⟨123, true, (364837/1000000)⟩, ⟨58, true, (55377/125000)⟩, ⟨59, true, (364969/1000000)⟩, ⟨14, true, (84829/200000)⟩, ⟨39, true, (110253/250000)⟩, ⟨24, true, (42987/125000)⟩, ⟨278, true, (79187/500000)⟩, ⟨578, true, (12091/125000)⟩, ⟨369, true, (186969/1000000)⟩, ⟨137, true, (84509/500000)⟩, ⟨168, true, (12801/100000)⟩, ⟨479, true, (156381/1000000)⟩, ⟨569, true, (178969/1000000)⟩, ⟨46, true, (130447/1000000)⟩, ⟨236, true, (178837/1000000)⟩, ⟨179, true, (147007/1000000)⟩, ⟨78, true, (169227/1000000)⟩, ⟨38, true, (30113/250000)⟩, ⟨149, true, (126611/1000000)⟩, ⟨146, true, (100349/500000)⟩, ⟨138, true, (35729/200000)⟩, ⟨36, true, (161043/1000000)⟩, ⟨28, true, (118767/1000000)⟩, ⟨389, true, (74937/250000)⟩, ⟨245, true, (299489/1000000)⟩, ⟨124, true, (716367/1000000)⟩, ⟨89, true, (142131/200000)⟩, ⟨239, true, (6139/25000)⟩, ⟨289, true, (445171/1000000)⟩, ⟨127, true, (341903/1000000)⟩, ⟨457, true, (113489/1000000)⟩, ⟨378, true, (28437/250000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨15, true, (348061/1000000)⟩, ⟨156, true, (162061/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨135, false, (437007/500000)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (456635421853/1000000000000)⟩, ⟨249, true, (27717632901/62500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 31, 33, 37, 39, 40, 43, 45, 51, 52, 53, 54, 58, 59, 62, 63, 70, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [66, 78, 93, 31, 26, 41, 71], ⟨678, true, (106979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 79, 94, 32, 37, 34, 8], ⟨689, true, (183641/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [64, 46, 95, 96, 17, 36, 37], ⟨246, true, (370737/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [65, 47, 96, 97, 98, 43, 6], ⟨467, true, (107451/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 26, 96, 98, 101, 18], ⟨36, true, (16379/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [65, 27, 97, 99, 16, 41], ⟨68, true, (175971/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [66, 28, 98, 100, 38, 15, 44], ⟨268, true, (101767/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [66, 85, 93, 31, 96, 88, 35], ⟨469, true, (209033/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (209033/1000000)⟩, ⟨268, true, (101767/500000)⟩, ⟨68, true, (175971/1000000)⟩, ⟨36, true, (16379/100000)⟩, ⟨467, true, (107451/1000000)⟩, ⟨246, true, (370737/1000000)⟩, ⟨689, true, (183641/500000)⟩, ⟨678, true, (106979/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 11, 47, 98, 14, 91], ⟨347, true, (99103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 30, 14, 99, 100, 91, 42], ⟨378, true, (116063/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [64, 27, 26, 97, 109, 104, 4], ⟨67, true, (25707/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [65, 28, 27, 98, 109, 23, 47], ⟨79, true, (86869/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [64, 84, 96, 98, 103, 42, 45], ⟨368, true, (75653/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [64, 83, 18, 29, 47, 88, 87], ⟨457, true, (57873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 35, 91, 5, 24, 49, 99], ⟨127, true, (349713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [64, 36, 92, 6, 93, 44, 87], ⟨167, true, (26523/250000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (26523/250000)⟩, ⟨127, true, (349713/1000000)⟩, ⟨457, true, (57873/500000)⟩, ⟨368, true, (75653/500000)⟩, ⟨79, true, (86869/250000)⟩, ⟨67, true, (25707/250000)⟩, ⟨378, true, (116063/1000000)⟩, ⟨347, true, (99103/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 16, 35, 95, 98, 91, 24], ⟨478, true, (123899/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 88, 34, 17, 18, 95, 4], ⟨367, true, (17909/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [63, 88, 43, 89, 28, 109, 55], ⟨237, true, (158487/1000000)⟩⟩, ⟨.polynomial 45, [31, 87], ⟨259, true, (273667/1000000)⟩⟩, ⟨.polynomial 46, [56, 88], ⟨289, true, (227927/500000)⟩⟩, ⟨.polynomial 47, [31, 73], ⟨239, true, (253819/1000000)⟩⟩, ⟨.polynomial 70, [57, 74], ⟨249, true, (228739/500000)⟩⟩, ⟨.polynomial 48, [12, 22], ⟨89, true, (716657/1000000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (716657/1000000)⟩, ⟨249, true, (228739/500000)⟩, ⟨239, true, (253819/1000000)⟩, ⟨289, true, (227927/500000)⟩, ⟨259, true, (273667/1000000)⟩, ⟨237, true, (158487/1000000)⟩, ⟨367, true, (17909/125000)⟩, ⟨478, true, (123899/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨89, true, (716657/1000000)⟩, ⟨249, true, (228739/500000)⟩, ⟨239, true, (253819/1000000)⟩, ⟨289, true, (227927/500000)⟩, ⟨259, true, (273667/1000000)⟩, ⟨237, true, (158487/1000000)⟩, ⟨367, true, (17909/125000)⟩, ⟨478, true, (123899/1000000)⟩, ⟨167, true, (26523/250000)⟩, ⟨127, true, (349713/1000000)⟩, ⟨457, true, (57873/500000)⟩, ⟨79, true, (86869/250000)⟩, ⟨67, true, (25707/250000)⟩, ⟨378, true, (116063/1000000)⟩, ⟨469, true, (209033/1000000)⟩, ⟨268, true, (101767/500000)⟩, ⟨68, true, (175971/1000000)⟩, ⟨36, true, (16379/100000)⟩, ⟨467, true, (107451/1000000)⟩, ⟨246, true, (370737/1000000)⟩, ⟨689, true, (183641/500000)⟩, ⟨678, true, (106979/1000000)⟩, ⟨579, true, (80107/500000)⟩, ⟨489, true, (157519/1000000)⟩, ⟨234, true, (156783/1000000)⟩, ⟨189, true, (333007/1000000)⟩, ⟨123, true, (364837/1000000)⟩, ⟨59, true, (364969/1000000)⟩, ⟨14, true, (84829/200000)⟩, ⟨24, true, (42987/125000)⟩, ⟨369, true, (186969/1000000)⟩, ⟨168, true, (12801/100000)⟩, ⟨46, true, (130447/1000000)⟩, ⟨38, true, (30113/250000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨15, true, (348061/1000000)⟩, ⟨156, true, (162061/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (456635421853/1000000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 30, 31, 34, 36, 37, 39, 42, 44, 47, 51, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [18, 8], ⟨124, true, (720393/1000000)⟩⟩, ⟨.polynomial 51, [18, 83, 31], ⟨39, true, (443759/1000000)⟩⟩, ⟨.polynomial 0, [34, 84, 16], ⟨49, true, (2703/6250)⟩⟩, ⟨.polynomial 52, [86, 15, 11], ⟨17, true, (1887/6250)⟩⟩, ⟨.polynomial 71, [87, 20, 35], ⟨18, true, (396981/1000000)⟩⟩, ⟨.polynomial 53, [10, 83, 75], ⟨235, true, (344487/1000000)⟩⟩, ⟨.polynomial 54, [86, 84, 16], ⟨245, true, (150873/500000)⟩⟩, ⟨.polynomial 72, [84, 22, 38], ⟨128, true, (13267/31250)⟩⟩]
def state18 : List Endpoint := [⟨128, true, (13267/31250)⟩, ⟨245, true, (150873/500000)⟩, ⟨235, true, (344487/1000000)⟩, ⟨18, true, (396981/1000000)⟩, ⟨17, true, (1887/6250)⟩, ⟨49, true, (2703/6250)⟩, ⟨39, true, (443759/1000000)⟩, ⟨124, true, (720393/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 55, [78, 76, 30], ⟨359, true, (173107/500000)⟩⟩, ⟨.polynomial 56, [22, 77, 70], ⟨389, true, (302063/1000000)⟩⟩, ⟨.polynomial 73, [28, 17, 31], ⟨468, true, (338329/1000000)⟩⟩, ⟨.polynomial 1, [101, 38, 99, 98, 67], ⟨25, true, (256209/1000000)⟩⟩, ⟨.polynomial 2, [102, 12, 100, 45, 68], ⟨28, true, (122029/1000000)⟩⟩, ⟨.polynomial 3, [100, 95, 11, 97, 64], ⟨36, true, (164209/1000000)⟩⟩, ⟨.polynomial 59, [43, 81, 42, 7, 62], ⟨45, true, (200281/1000000)⟩⟩, ⟨.polynomial 6, [43, 95, 100, 14, 75], ⟨147, true, (86687/500000)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (86687/500000)⟩, ⟨45, true, (200281/1000000)⟩, ⟨36, true, (164209/1000000)⟩, ⟨28, true, (122029/1000000)⟩, ⟨25, true, (256209/1000000)⟩, ⟨468, true, (338329/1000000)⟩, ⟨389, true, (302063/1000000)⟩, ⟨359, true, (173107/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [40, 0, 96, 90, 64], ⟨347, true, (99213/1000000)⟩⟩, ⟨.polynomial 7, [16, 86, 94, 91, 67], ⟨146, true, (201297/1000000)⟩⟩, ⟨.polynomial 9, [44, 82, 94, 89, 64], ⟨139, true, (64253/250000)⟩⟩, ⟨.polynomial 10, [18, 83, 95, 86, 65], ⟨149, true, (31767/250000)⟩⟩, ⟨.polynomial 11, [105, 29, 16, 100, 59], ⟨27, true, (32017/200000)⟩⟩, ⟨.polynomial 12, [8, 11, 21, 102, 63], ⟨38, true, (61303/500000)⟩⟩, ⟨.polynomial 13, [17, 83, 22, 84, 59], ⟨78, true, (85921/500000)⟩⟩, ⟨.polynomial 74, [104, 48, 15, 13, 65], ⟨138, true, (188581/1000000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (188581/1000000)⟩, ⟨78, true, (85921/500000)⟩, ⟨38, true, (61303/500000)⟩, ⟨27, true, (32017/200000)⟩, ⟨149, true, (31767/250000)⟩, ⟨139, true, (64253/250000)⟩, ⟨146, true, (201297/1000000)⟩, ⟨347, true, (99213/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [51, 47, 24, 89, 78], ⟨589, true, (158473/1000000)⟩⟩, ⟨.polynomial 15, [87, 22, 86, 53, 50, 110, 80], ⟨179, true, (149879/1000000)⟩⟩, ⟨.polynomial 16, [52, 110, 95, 14, 103, 113, 79], ⟨236, true, (90371/500000)⟩⟩, ⟨.polynomial 17, [20, 110, 94, 116, 26, 111, 73], ⟨46, true, (3279/25000)⟩⟩, ⟨.polynomial 18, [21, 24, 95, 7, 107, 113, 76], ⟨57, true, (178561/1000000)⟩⟩, ⟨.polynomial 75, [14, 104, 94, 118, 56, 48, 83], ⟨256, true, (4151/20000)⟩⟩, ⟨.polynomial 22, [114, 11, 112, 101, 57, 99, 87], ⟨569, true, (180877/1000000)⟩⟩, ⟨.polynomial 62, [6, 116, 31, 41, 58, 38, 83], ⟨479, true, (164069/1000000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (164069/1000000)⟩, ⟨569, true, (180877/1000000)⟩, ⟨256, true, (4151/20000)⟩, ⟨57, true, (178561/1000000)⟩, ⟨46, true, (3279/25000)⟩, ⟨236, true, (90371/500000)⟩, ⟨179, true, (149879/1000000)⟩, ⟨589, true, (158473/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 25, [10, 95, 22, 115, 32, 101, 88], ⟨168, true, (32299/250000)⟩⟩, ⟨.polynomial 76, [59, 53, 9, 108, 114, 96, 77], ⟨369, true, (99387/500000)⟩⟩, ⟨.polynomial 65, [19, 95, 99, 11, 61, 41, 88], ⟨578, true, (20381/200000)⟩⟩, ⟨.polynomial 27, [59, 97, 34, 48, 61, 42, 76], ⟨278, true, (41341/250000)⟩⟩, ⟨.polynomial 28, [15, 121, 116], ⟨24, true, (69217/200000)⟩⟩, ⟨.polynomial 29, [23, 119, 3], ⟨39, true, (455983/1000000)⟩⟩, ⟨.polynomial 30, [10, 121, 20], ⟨14, true, (425457/1000000)⟩⟩, ⟨.polynomial 34, [123, 121, 8], ⟨59, true, (366877/1000000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (366877/1000000)⟩, ⟨14, true, (425457/1000000)⟩, ⟨39, true, (455983/1000000)⟩, ⟨24, true, (69217/200000)⟩, ⟨278, true, (41341/250000)⟩, ⟨578, true, (20381/200000)⟩, ⟨369, true, (99387/500000)⟩, ⟨168, true, (32299/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨59, true, (366877/1000000)⟩, ⟨14, true, (425457/1000000)⟩, ⟨39, true, (455983/1000000)⟩, ⟨24, true, (69217/200000)⟩, ⟨278, true, (41341/250000)⟩, ⟨578, true, (20381/200000)⟩, ⟨369, true, (99387/500000)⟩, ⟨168, true, (32299/250000)⟩, ⟨479, true, (164069/1000000)⟩, ⟨569, true, (180877/1000000)⟩, ⟨256, true, (4151/20000)⟩, ⟨57, true, (178561/1000000)⟩, ⟨46, true, (3279/25000)⟩, ⟨236, true, (90371/500000)⟩, ⟨179, true, (149879/1000000)⟩, ⟨138, true, (188581/1000000)⟩, ⟨78, true, (85921/500000)⟩, ⟨38, true, (61303/500000)⟩, ⟨27, true, (32017/200000)⟩, ⟨149, true, (31767/250000)⟩, ⟨146, true, (201297/1000000)⟩, ⟨347, true, (99213/1000000)⟩, ⟨147, true, (86687/500000)⟩, ⟨45, true, (200281/1000000)⟩, ⟨36, true, (164209/1000000)⟩, ⟨28, true, (122029/1000000)⟩, ⟨468, true, (338329/1000000)⟩, ⟨389, true, (302063/1000000)⟩, ⟨359, true, (173107/500000)⟩, ⟨245, true, (150873/500000)⟩, ⟨235, true, (344487/1000000)⟩, ⟨124, true, (720393/1000000)⟩, ⟨89, true, (716657/1000000)⟩, ⟨249, true, (228739/500000)⟩, ⟨239, true, (253819/1000000)⟩, ⟨289, true, (227927/500000)⟩, ⟨259, true, (273667/1000000)⟩, ⟨367, true, (17909/125000)⟩, ⟨478, true, (123899/1000000)⟩, ⟨127, true, (349713/1000000)⟩, ⟨457, true, (57873/500000)⟩, ⟨79, true, (86869/250000)⟩, ⟨378, true, (116063/1000000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨15, true, (348061/1000000)⟩, ⟨156, true, (162061/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [11, 16, 5], ⟨58, true, (113077/250000)⟩⟩, ⟨.polynomial 37, [14, 87, 79], ⟨123, true, (183371/500000)⟩⟩, ⟨.polynomial 77, [12, 88, 47], ⟨125, true, (462611/1000000)⟩⟩, ⟨.polynomial 67, [90, 7, 8], ⟨258, true, (360269/1000000)⟩⟩, ⟨.polynomial 39, [26, 42, 75], ⟨148, true, (390273/1000000)⟩⟩, ⟨.polynomial 40, [76, 19, 75], ⟨189, true, (335879/1000000)⟩⟩, ⟨.polynomial 42, [47, 74], ⟨279, true, (95157/500000)⟩⟩, ⟨.polynomial 68, [37, 65], ⟨234, true, (161513/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (161513/1000000)⟩, ⟨279, true, (95157/500000)⟩, ⟨189, true, (335879/1000000)⟩, ⟨148, true, (390273/1000000)⟩, ⟨258, true, (360269/1000000)⟩, ⟨125, true, (462611/1000000)⟩, ⟨123, true, (183371/500000)⟩, ⟨58, true, (113077/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [3, 54], ⟨489, true, (80173/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [78, 97, 102, 27, 10, 40], ⟨147, true, (173573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [79, 98, 103, 28, 10, 46, 84], ⟨579, true, (80927/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 95, 101, 108, 106, 41, 39], ⟨356, true, (402783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [80, 96, 102, 109, 35, 41, 86], ⟨456, true, (156519/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [80, 34, 106, 107, 57, 93, 89], ⟨157, true, (216811/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [81, 35, 107, 108, 106, 2, 1], ⟨567, true, (148171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 93, 106, 39, 31, 57, 86], ⟨678, true, (107689/1000000)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (107689/1000000)⟩, ⟨567, true, (148171/1000000)⟩, ⟨157, true, (216811/1000000)⟩, ⟨456, true, (156519/1000000)⟩, ⟨356, true, (402783/1000000)⟩, ⟨579, true, (80927/500000)⟩, ⟨147, true, (173573/1000000)⟩, ⟨489, true, (80173/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [82, 94, 107, 40, 48, 43, 10], ⟨689, true, (185217/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 62, 108, 109, 20, 46, 48], ⟨246, true, (23327/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [80, 63, 109, 110, 111, 58, 8], ⟨467, true, (107893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [79, 28, 109, 111, 114, 21], ⟨36, true, (166073/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [80, 29, 110, 112, 19, 52], ⟨68, true, (2786/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [81, 30, 111, 113, 46, 17, 56], ⟨268, true, (209287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 100, 108, 35, 55, 103, 41], ⟨469, true, (52859/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [82, 101, 109, 36, 20, 103], ⟨156, true, (3259/20000)⟩⟩]
def state25 : List Endpoint := [⟨156, true, (3259/20000)⟩, ⟨469, true, (52859/250000)⟩, ⟨268, true, (209287/1000000)⟩, ⟨68, true, (2786/15625)⟩, ⟨36, true, (166073/1000000)⟩, ⟨467, true, (107893/1000000)⟩, ⟨246, true, (23327/62500)⟩, ⟨689, true, (185217/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [81, 14, 63, 112, 16, 107], ⟨347, true, (25049/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 33, 18, 113, 114, 107, 52], ⟨378, true, (116321/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [80, 31, 30, 113, 123, 118, 5], ⟨67, true, (20621/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [81, 32, 31, 114, 123, 27, 59], ⟨79, true, (69871/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [80, 100, 112, 114, 117, 43, 55], ⟨368, true, (153749/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [80, 99, 22, 33, 58, 104, 103], ⟨457, true, (57997/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [79, 38, 107, 5, 28, 61, 115], ⟨127, true, (175737/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [80, 39, 108, 6, 109, 51, 103], ⟨167, true, (26541/250000)⟩⟩]
def state26 : List Endpoint := [⟨167, true, (26541/250000)⟩, ⟨127, true, (175737/500000)⟩, ⟨457, true, (57997/500000)⟩, ⟨368, true, (153749/1000000)⟩, ⟨79, true, (69871/200000)⟩, ⟨67, true, (20621/200000)⟩, ⟨378, true, (116321/1000000)⟩, ⟨347, true, (25049/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨167, true, (26541/250000)⟩, ⟨127, true, (175737/500000)⟩, ⟨457, true, (57997/500000)⟩, ⟨368, true, (153749/1000000)⟩, ⟨79, true, (69871/200000)⟩, ⟨67, true, (20621/200000)⟩, ⟨378, true, (116321/1000000)⟩, ⟨156, true, (3259/20000)⟩, ⟨469, true, (52859/250000)⟩, ⟨268, true, (209287/1000000)⟩, ⟨68, true, (2786/15625)⟩, ⟨36, true, (166073/1000000)⟩, ⟨467, true, (107893/1000000)⟩, ⟨246, true, (23327/62500)⟩, ⟨689, true, (185217/500000)⟩, ⟨678, true, (107689/1000000)⟩, ⟨567, true, (148171/1000000)⟩, ⟨157, true, (216811/1000000)⟩, ⟨356, true, (402783/1000000)⟩, ⟨579, true, (80927/500000)⟩, ⟨489, true, (80173/500000)⟩, ⟨234, true, (161513/1000000)⟩, ⟨189, true, (335879/1000000)⟩, ⟨123, true, (183371/500000)⟩, ⟨59, true, (366877/1000000)⟩, ⟨14, true, (425457/1000000)⟩, ⟨24, true, (69217/200000)⟩, ⟨578, true, (20381/200000)⟩, ⟨369, true, (99387/500000)⟩, ⟨168, true, (32299/250000)⟩, ⟨256, true, (4151/20000)⟩, ⟨46, true, (3279/25000)⟩, ⟨179, true, (149879/1000000)⟩, ⟨38, true, (61303/500000)⟩, ⟨149, true, (31767/250000)⟩, ⟨468, true, (338329/1000000)⟩, ⟨124, true, (720393/1000000)⟩, ⟨89, true, (716657/1000000)⟩, ⟨239, true, (253819/1000000)⟩, ⟨367, true, (17909/125000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 30, 32, 33, 35, 37, 38, 39, 42, 44, 46, 49, 51, 58, 63, 64, 66, 69, 75, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [40, 16, 39, 74, 77, 70, 35], ⟨478, true, (124947/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [43, 67, 28, 18, 19, 74, 4], ⟨367, true, (28997/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [43, 67, 34, 68, 25, 86, 40], ⟨237, true, (32011/200000)⟩⟩, ⟨.polynomial 45, [27, 66], ⟨259, true, (137549/500000)⟩⟩, ⟨.polynomial 46, [41, 67], ⟨289, true, (57463/125000)⟩⟩, ⟨.polynomial 47, [28, 52], ⟨239, true, (31893/125000)⟩⟩, ⟨.polynomial 70, [42, 53], ⟨249, true, (460049/1000000)⟩⟩, ⟨.polynomial 48, [12, 22], ⟨89, true, (179411/250000)⟩⟩]
def state27 : List Endpoint := [⟨89, true, (179411/250000)⟩, ⟨249, true, (460049/1000000)⟩, ⟨239, true, (31893/125000)⟩, ⟨289, true, (57463/125000)⟩, ⟨259, true, (137549/500000)⟩, ⟨237, true, (32011/200000)⟩, ⟨367, true, (28997/200000)⟩, ⟨478, true, (124947/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 49, [20, 8], ⟨124, true, (720907/1000000)⟩⟩, ⟨.polynomial 51, [20, 94, 37], ⟨39, true, (457847/1000000)⟩⟩, ⟨.polynomial 0, [41, 95, 18], ⟨49, true, (108899/250000)⟩⟩, ⟨.polynomial 52, [97, 16, 11], ⟨17, true, (302269/1000000)⟩⟩, ⟨.polynomial 71, [98, 22, 41], ⟨18, true, (801/2000)⟩⟩, ⟨.polynomial 53, [10, 95, 87], ⟨235, true, (69211/200000)⟩⟩, ⟨.polynomial 54, [97, 96, 16], ⟨245, true, (150997/500000)⟩⟩, ⟨.polynomial 78, [45, 96, 22], ⟨125, true, (927/2000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (927/2000)⟩, ⟨245, true, (150997/500000)⟩, ⟨235, true, (69211/200000)⟩, ⟨18, true, (801/2000)⟩, ⟨17, true, (302269/1000000)⟩, ⟨49, true, (108899/250000)⟩, ⟨39, true, (457847/1000000)⟩, ⟨124, true, (720907/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 72, [97, 25, 45], ⟨128, true, (431483/1000000)⟩⟩, ⟨.polynomial 55, [91, 89, 36], ⟨359, true, (173927/500000)⟩⟩, ⟨.polynomial 56, [24, 90, 83], ⟨389, true, (302321/1000000)⟩⟩, ⟨.polynomial 73, [31, 18, 34], ⟨468, true, (340529/1000000)⟩⟩, ⟨.polynomial 1, [113, 44, 111, 110, 80], ⟨25, true, (10257/40000)⟩⟩, ⟨.polynomial 2, [114, 13, 112, 54, 81], ⟨28, true, (15359/125000)⟩⟩, ⟨.polynomial 3, [112, 107, 12, 109, 77], ⟨36, true, (83179/500000)⟩⟩, ⟨.polynomial 59, [49, 94, 48, 8, 75], ⟨45, true, (100597/500000)⟩⟩]
def state29 : List Endpoint := [⟨45, true, (100597/500000)⟩, ⟨36, true, (83179/500000)⟩, ⟨28, true, (15359/125000)⟩, ⟨25, true, (10257/40000)⟩, ⟨468, true, (340529/1000000)⟩, ⟨389, true, (302321/1000000)⟩, ⟨359, true, (173927/500000)⟩, ⟨128, true, (431483/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 6, [49, 107, 112, 15, 88], ⟨147, true, (173651/1000000)⟩⟩, ⟨.polynomial 60, [46, 0, 108, 103, 77], ⟨347, true, (10021/100000)⟩⟩, ⟨.polynomial 7, [17, 99, 107, 104, 80], ⟨146, true, (100687/500000)⟩⟩, ⟨.polynomial 79, [50, 61, 107, 105, 79], ⟨139, true, (257341/1000000)⟩⟩, ⟨.polynomial 8, [12, 101, 109, 103, 82], ⟨156, true, (81541/500000)⟩⟩, ⟨.polynomial 10, [20, 97, 109, 100, 79], ⟨149, true, (127127/1000000)⟩⟩, ⟨.polynomial 11, [118, 31, 18, 113, 73], ⟨27, true, (160603/1000000)⟩⟩, ⟨.polynomial 12, [9, 12, 23, 115, 77], ⟨38, true, (61527/500000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (61527/500000)⟩, ⟨27, true, (160603/1000000)⟩, ⟨149, true, (127127/1000000)⟩, ⟨156, true, (81541/500000)⟩, ⟨139, true, (257341/1000000)⟩, ⟨146, true, (100687/500000)⟩, ⟨347, true, (10021/100000)⟩, ⟨147, true, (173651/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 13, [19, 97, 24, 98, 73], ⟨78, true, (172537/1000000)⟩⟩, ⟨.polynomial 74, [117, 55, 16, 14, 79], ⟨138, true, (23939/125000)⟩⟩, ⟨.polynomial 61, [58, 54, 26, 103, 92], ⟨589, true, (80149/500000)⟩⟩, ⟨.polynomial 15, [101, 24, 100, 60, 57, 123, 94], ⟨179, true, (150799/1000000)⟩⟩, ⟨.polynomial 16, [59, 123, 109, 15, 117, 126, 93], ⟨236, true, (22631/125000)⟩⟩, ⟨.polynomial 17, [22, 123, 108, 129, 28, 124, 87], ⟨46, true, (131247/1000000)⟩⟩, ⟨.polynomial 18, [23, 26, 109, 7, 22, 126, 90], ⟨57, true, (2806/15625)⟩⟩, ⟨.polynomial 75, [15, 118, 108, 131, 63, 52, 97], ⟨256, true, (20973/100000)⟩⟩]
def state31 : List Endpoint := [⟨256, true, (20973/100000)⟩, ⟨57, true, (2806/15625)⟩, ⟨46, true, (131247/1000000)⟩, ⟨236, true, (22631/125000)⟩, ⟨179, true, (150799/1000000)⟩, ⟨589, true, (80149/500000)⟩, ⟨138, true, (23939/125000)⟩, ⟨78, true, (172537/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨256, true, (20973/100000)⟩, ⟨57, true, (2806/15625)⟩, ⟨46, true, (131247/1000000)⟩, ⟨236, true, (22631/125000)⟩, ⟨179, true, (150799/1000000)⟩, ⟨589, true, (80149/500000)⟩, ⟨138, true, (23939/125000)⟩, ⟨78, true, (172537/1000000)⟩, ⟨38, true, (61527/500000)⟩, ⟨27, true, (160603/1000000)⟩, ⟨149, true, (127127/1000000)⟩, ⟨156, true, (81541/500000)⟩, ⟨139, true, (257341/1000000)⟩, ⟨146, true, (100687/500000)⟩, ⟨347, true, (10021/100000)⟩, ⟨147, true, (173651/1000000)⟩, ⟨45, true, (100597/500000)⟩, ⟨36, true, (83179/500000)⟩, ⟨28, true, (15359/125000)⟩, ⟨468, true, (340529/1000000)⟩, ⟨389, true, (302321/1000000)⟩, ⟨359, true, (173927/500000)⟩, ⟨245, true, (150997/500000)⟩, ⟨235, true, (69211/200000)⟩, ⟨124, true, (720907/1000000)⟩, ⟨89, true, (179411/250000)⟩, ⟨249, true, (460049/1000000)⟩, ⟨239, true, (31893/125000)⟩, ⟨289, true, (57463/125000)⟩, ⟨259, true, (137549/500000)⟩, ⟨367, true, (28997/200000)⟩, ⟨478, true, (124947/1000000)⟩, ⟨127, true, (175737/500000)⟩, ⟨457, true, (57997/500000)⟩, ⟨79, true, (69871/200000)⟩, ⟨378, true, (116321/1000000)⟩, ⟨689, true, (185217/500000)⟩, ⟨234, true, (161513/1000000)⟩, ⟨123, true, (183371/500000)⟩, ⟨59, true, (366877/1000000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 44, 46, 54, 61, 63, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [87, 12, 85, 75, 39, 73, 61], ⟨569, true, (453/2500)⟩⟩, ⟨.polynomial 62, [6, 89, 26, 34, 40, 32, 57], ⟨479, true, (2583/15625)⟩⟩, ⟨.polynomial 25, [10, 69, 22, 88, 27, 75, 62], ⟨168, true, (129387/1000000)⟩⟩, ⟨.polynomial 76, [41, 39, 9, 82, 87, 70, 51], ⟨369, true, (40283/200000)⟩⟩, ⟨.polynomial 65, [20, 69, 73, 11, 43, 35, 62], ⟨578, true, (12861/125000)⟩⟩, ⟨.polynomial 27, [42, 71, 29, 40, 43, 36, 50], ⟨278, true, (16687/100000)⟩⟩, ⟨.polynomial 28, [15, 94, 89], ⟨24, true, (346603/1000000)⟩⟩, ⟨.polynomial 29, [24, 92, 3], ⟨39, true, (460773/1000000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (460773/1000000)⟩, ⟨24, true, (346603/1000000)⟩, ⟨278, true, (16687/100000)⟩, ⟨578, true, (12861/125000)⟩, ⟨369, true, (40283/200000)⟩, ⟨168, true, (129387/1000000)⟩, ⟨479, true, (2583/15625)⟩, ⟨569, true, (453/2500)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 30, [10, 94, 21], ⟨14, true, (425621/1000000)⟩⟩, ⟨.polynomial 33, [96, 95, 20], ⟨15, true, (174541/500000)⟩⟩, ⟨.polynomial 34, [97, 95, 9], ⟨59, true, (459/1250)⟩⟩, ⟨.polynomial 66, [12, 18, 6], ⟨58, true, (455009/1000000)⟩⟩, ⟨.polynomial 37, [15, 93, 85], ⟨123, true, (45881/125000)⟩⟩, ⟨.polynomial 77, [13, 94, 24], ⟨125, true, (116453/250000)⟩⟩, ⟨.polynomial 67, [96, 8, 9], ⟨258, true, (181379/500000)⟩⟩, ⟨.polynomial 39, [30, 46, 81], ⟨148, true, (195799/500000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (195799/500000)⟩, ⟨258, true, (181379/500000)⟩, ⟨125, true, (116453/250000)⟩, ⟨123, true, (45881/125000)⟩, ⟨58, true, (455009/1000000)⟩, ⟨59, true, (459/1250)⟩, ⟨15, true, (174541/500000)⟩, ⟨14, true, (425621/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 40, [82, 20, 81], ⟨189, true, (336799/1000000)⟩⟩, ⟨.polynomial 42, [51, 80], ⟨279, true, (191343/1000000)⟩⟩, ⟨.polynomial 68, [41, 71], ⟨234, true, (20281/125000)⟩⟩, ⟨.polynomial 44, [3, 60], ⟨489, true, (16089/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [84, 103, 108, 29, 11, 44], ⟨147, true, (6947/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [85, 104, 109, 30, 10, 50, 90], ⟨579, true, (162119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [85, 101, 107, 114, 112, 45, 43], ⟨356, true, (8081/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [86, 102, 108, 115, 39, 45, 92], ⟨456, true, (156753/1000000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (156753/1000000)⟩, ⟨356, true, (8081/20000)⟩, ⟨579, true, (162119/1000000)⟩, ⟨147, true, (6947/40000)⟩, ⟨489, true, (16089/100000)⟩, ⟨234, true, (20281/125000)⟩, ⟨279, true, (191343/1000000)⟩, ⟨189, true, (336799/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [86, 38, 112, 113, 14, 99, 95], ⟨157, true, (217203/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [87, 39, 113, 114, 112, 2, 1], ⟨567, true, (148389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 99, 112, 43, 33, 61, 92], ⟨678, true, (107827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [88, 100, 113, 44, 52, 47, 10], ⟨689, true, (9277/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [85, 39, 114, 115, 21, 50, 52], ⟨246, true, (46707/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [86, 40, 115, 116, 117, 62, 8], ⟨467, true, (107943/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [85, 29, 115, 117, 120, 22], ⟨36, true, (41701/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [86, 30, 116, 118, 19, 56], ⟨68, true, (89433/500000)⟩⟩]
def state35 : List Endpoint := [⟨68, true, (89433/500000)⟩, ⟨36, true, (41701/250000)⟩, ⟨467, true, (107943/1000000)⟩, ⟨246, true, (46707/125000)⟩, ⟨689, true, (9277/25000)⟩, ⟨678, true, (107827/1000000)⟩, ⟨567, true, (148389/1000000)⟩, ⟨157, true, (217203/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [87, 31, 117, 119, 50, 17, 60], ⟨268, true, (210839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [87, 106, 114, 36, 59, 109, 43], ⟨469, true, (10593/50000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [88, 107, 115, 37, 20, 109], ⟨156, true, (81713/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [87, 14, 67, 118, 16, 113], ⟨347, true, (50181/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 34, 18, 119, 120, 113, 56], ⟨378, true, (2327/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [86, 32, 31, 119, 129, 124, 5], ⟨67, true, (103171/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [87, 33, 32, 120, 129, 27, 63], ⟨79, true, (349709/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [86, 106, 118, 120, 123, 45, 59], ⟨368, true, (30877/200000)⟩⟩]
def state36 : List Endpoint := [⟨368, true, (30877/200000)⟩, ⟨79, true, (349709/1000000)⟩, ⟨67, true, (103171/1000000)⟩, ⟨378, true, (2327/20000)⟩, ⟨347, true, (50181/500000)⟩, ⟨156, true, (81713/500000)⟩, ⟨469, true, (10593/50000)⟩, ⟨268, true, (210839/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨368, true, (30877/200000)⟩, ⟨79, true, (349709/1000000)⟩, ⟨67, true, (103171/1000000)⟩, ⟨378, true, (2327/20000)⟩, ⟨347, true, (50181/500000)⟩, ⟨156, true, (81713/500000)⟩, ⟨469, true, (10593/50000)⟩, ⟨268, true, (210839/1000000)⟩, ⟨68, true, (89433/500000)⟩, ⟨36, true, (41701/250000)⟩, ⟨467, true, (107943/1000000)⟩, ⟨246, true, (46707/125000)⟩, ⟨689, true, (9277/25000)⟩, ⟨678, true, (107827/1000000)⟩, ⟨567, true, (148389/1000000)⟩, ⟨157, true, (217203/1000000)⟩, ⟨356, true, (8081/20000)⟩, ⟨579, true, (162119/1000000)⟩, ⟨489, true, (16089/100000)⟩, ⟨234, true, (20281/125000)⟩, ⟨279, true, (191343/1000000)⟩, ⟨189, true, (336799/1000000)⟩, ⟨123, true, (45881/125000)⟩, ⟨59, true, (459/1250)⟩, ⟨14, true, (425621/1000000)⟩, ⟨24, true, (346603/1000000)⟩, ⟨278, true, (16687/100000)⟩, ⟨578, true, (12861/125000)⟩, ⟨369, true, (40283/200000)⟩, ⟨168, true, (129387/1000000)⟩, ⟨479, true, (2583/15625)⟩, ⟨256, true, (20973/100000)⟩, ⟨46, true, (131247/1000000)⟩, ⟨179, true, (150799/1000000)⟩, ⟨38, true, (61527/500000)⟩, ⟨149, true, (127127/1000000)⟩, ⟨146, true, (100687/500000)⟩, ⟨468, true, (340529/1000000)⟩, ⟨245, true, (150997/500000)⟩, ⟨124, true, (720907/1000000)⟩, ⟨89, true, (179411/250000)⟩, ⟨239, true, (31893/125000)⟩, ⟨367, true, (28997/200000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 27, 29, 31, 33, 34, 35, 36, 37, 38, 40, 42, 44, 48, 50, 53, 59, 62, 64, 65, 67, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 68, 20, 26, 38, 73, 72], ⟨457, true, (58011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [48, 31, 76, 5, 23, 40, 84], ⟨127, true, (70349/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 32, 77, 6, 78, 38, 72], ⟨167, true, (53087/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [46, 17, 45, 80, 83, 76, 40], ⟨478, true, (62617/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [49, 73, 31, 19, 20, 80, 4], ⟨367, true, (36333/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [49, 73, 38, 74, 27, 92, 46], ⟨237, true, (160307/1000000)⟩⟩, ⟨.polynomial 45, [29, 72], ⟨259, true, (13767/50000)⟩⟩, ⟨.polynomial 46, [47, 73], ⟨289, true, (460337/1000000)⟩⟩]
def state37 : List Endpoint := [⟨289, true, (460337/1000000)⟩, ⟨259, true, (13767/50000)⟩, ⟨237, true, (160307/1000000)⟩, ⟨367, true, (36333/250000)⟩, ⟨478, true, (62617/500000)⟩, ⟨167, true, (53087/500000)⟩, ⟨127, true, (70349/200000)⟩, ⟨457, true, (58011/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [30, 58], ⟨239, true, (255357/1000000)⟩⟩, ⟨.polynomial 70, [48, 59], ⟨249, true, (460377/1000000)⟩⟩, ⟨.polynomial 48, [12, 23], ⟨89, true, (89731/125000)⟩⟩, ⟨.polynomial 49, [21, 8], ⟨124, true, (720967/1000000)⟩⟩, ⟨.polynomial 51, [21, 100, 40], ⟨39, true, (461219/1000000)⟩⟩, ⟨.polynomial 0, [45, 101, 19], ⟨49, true, (436107/1000000)⟩⟩, ⟨.polynomial 52, [103, 16, 11], ⟨17, true, (60469/200000)⟩⟩, ⟨.polynomial 71, [104, 23, 44], ⟨18, true, (401253/1000000)⟩⟩]
def state38 : List Endpoint := [⟨18, true, (401253/1000000)⟩, ⟨17, true, (60469/200000)⟩, ⟨49, true, (436107/1000000)⟩, ⟨39, true, (461219/1000000)⟩, ⟨124, true, (720967/1000000)⟩, ⟨89, true, (89731/125000)⟩, ⟨249, true, (460377/1000000)⟩, ⟨239, true, (255357/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [10, 101, 93], ⟨235, true, (346307/1000000)⟩⟩, ⟨.polynomial 54, [103, 102, 16], ⟨245, true, (151011/500000)⟩⟩, ⟨.polynomial 78, [49, 102, 23], ⟨125, true, (116539/250000)⟩⟩, ⟨.polynomial 72, [103, 26, 48], ⟨128, true, (216613/500000)⟩⟩, ⟨.polynomial 55, [97, 95, 37], ⟨359, true, (348119/1000000)⟩⟩, ⟨.polynomial 56, [24, 96, 89], ⟨389, true, (6047/20000)⟩⟩, ⟨.polynomial 73, [32, 18, 35], ⟨468, true, (85251/250000)⟩⟩, ⟨.polynomial 1, [119, 46, 117, 116, 86], ⟨25, true, (256461/1000000)⟩⟩]
def state39 : List Endpoint := [⟨25, true, (256461/1000000)⟩, ⟨468, true, (85251/250000)⟩, ⟨389, true, (6047/20000)⟩, ⟨359, true, (348119/1000000)⟩, ⟨128, true, (216613/500000)⟩, ⟨125, true, (116539/250000)⟩, ⟨245, true, (151011/500000)⟩, ⟨235, true, (346307/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨25, true, (256461/1000000)⟩, ⟨468, true, (85251/250000)⟩, ⟨389, true, (6047/20000)⟩, ⟨359, true, (348119/1000000)⟩, ⟨128, true, (216613/500000)⟩, ⟨125, true, (116539/250000)⟩, ⟨245, true, (151011/500000)⟩, ⟨235, true, (346307/1000000)⟩, ⟨18, true, (401253/1000000)⟩, ⟨17, true, (60469/200000)⟩, ⟨49, true, (436107/1000000)⟩, ⟨39, true, (461219/1000000)⟩, ⟨124, true, (720967/1000000)⟩, ⟨89, true, (89731/125000)⟩, ⟨249, true, (460377/1000000)⟩, ⟨239, true, (255357/1000000)⟩, ⟨289, true, (460337/1000000)⟩, ⟨259, true, (13767/50000)⟩, ⟨367, true, (36333/250000)⟩, ⟨478, true, (62617/500000)⟩, ⟨127, true, (70349/200000)⟩, ⟨457, true, (58011/500000)⟩, ⟨79, true, (349709/1000000)⟩, ⟨378, true, (2327/20000)⟩, ⟨246, true, (46707/125000)⟩, ⟨689, true, (9277/25000)⟩, ⟨489, true, (16089/100000)⟩, ⟨234, true, (20281/125000)⟩, ⟨189, true, (336799/1000000)⟩, ⟨123, true, (45881/125000)⟩, ⟨59, true, (459/1250)⟩, ⟨14, true, (425621/1000000)⟩, ⟨24, true, (346603/1000000)⟩, ⟨38, true, (61527/500000)⟩, ⟨149, true, (127127/1000000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 25, 27, 35, 36, 42, 43, 45, 46, 47, 48, 49, 58, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 2, [88, 13, 86, 33, 55], ⟨28, true, (123047/1000000)⟩⟩, ⟨.polynomial 3, [86, 81, 12, 83, 51], ⟨36, true, (20859/125000)⟩⟩, ⟨.polynomial 59, [34, 68, 33, 8, 49], ⟨45, true, (40269/200000)⟩⟩, ⟨.polynomial 6, [34, 81, 86, 15, 62], ⟨147, true, (34737/200000)⟩⟩, ⟨.polynomial 60, [31, 0, 82, 77, 51], ⟨347, true, (25091/250000)⟩⟩, ⟨.polynomial 7, [17, 73, 81, 78, 54], ⟨146, true, (201383/1000000)⟩⟩, ⟨.polynomial 79, [35, 40, 81, 79, 53], ⟨139, true, (257411/1000000)⟩⟩, ⟨.polynomial 8, [12, 75, 83, 77, 56], ⟨156, true, (163477/1000000)⟩⟩]
def state40 : List Endpoint := [⟨156, true, (163477/1000000)⟩, ⟨139, true, (257411/1000000)⟩, ⟨146, true, (201383/1000000)⟩, ⟨347, true, (25091/250000)⟩, ⟨147, true, (34737/200000)⟩, ⟨45, true, (40269/200000)⟩, ⟨36, true, (20859/125000)⟩, ⟨28, true, (123047/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 10, [20, 71, 83, 74, 53], ⟨149, true, (63567/500000)⟩⟩, ⟨.polynomial 11, [92, 29, 18, 87, 47], ⟨27, true, (10043/62500)⟩⟩, ⟨.polynomial 12, [9, 12, 23, 89, 51], ⟨38, true, (123143/1000000)⟩⟩, ⟨.polynomial 13, [19, 71, 24, 72, 47], ⟨78, true, (34537/200000)⟩⟩, ⟨.polynomial 74, [91, 40, 16, 14, 53], ⟨138, true, (48063/250000)⟩⟩, ⟨.polynomial 61, [43, 39, 26, 77, 66], ⟨589, true, (160643/1000000)⟩⟩, ⟨.polynomial 15, [75, 24, 74, 45, 42, 97, 68], ⟨179, true, (151/1000)⟩⟩, ⟨.polynomial 16, [44, 97, 83, 15, 91, 100, 67], ⟨236, true, (90549/500000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (90549/500000)⟩, ⟨179, true, (151/1000)⟩, ⟨589, true, (160643/1000000)⟩, ⟨138, true, (48063/250000)⟩, ⟨78, true, (34537/200000)⟩, ⟨38, true, (123143/1000000)⟩, ⟨27, true, (10043/62500)⟩, ⟨149, true, (63567/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 17, [22, 97, 82, 103, 28, 98, 61], ⟨46, true, (131257/1000000)⟩⟩, ⟨.polynomial 18, [23, 26, 83, 7, 22, 100, 64], ⟨57, true, (179919/1000000)⟩⟩, ⟨.polynomial 75, [15, 92, 82, 105, 48, 42, 71], ⟨256, true, (2101/10000)⟩⟩, ⟨.polynomial 22, [101, 12, 99, 89, 49, 87, 75], ⟨569, true, (22657/125000)⟩⟩, ⟨.polynomial 62, [6, 103, 33, 41, 50, 39, 71], ⟨479, true, (165567/1000000)⟩⟩, ⟨.polynomial 25, [10, 83, 23, 102, 34, 89, 76], ⟨168, true, (8089/62500)⟩⟩, ⟨.polynomial 76, [51, 47, 9, 96, 101, 84, 65], ⟨369, true, (40387/200000)⟩⟩, ⟨.polynomial 65, [20, 83, 87, 11, 53, 42, 76], ⟨578, true, (10311/100000)⟩⟩]
def state42 : List Endpoint := [⟨578, true, (10311/100000)⟩, ⟨369, true, (40387/200000)⟩, ⟨168, true, (8089/62500)⟩, ⟨479, true, (165567/1000000)⟩, ⟨569, true, (22657/125000)⟩, ⟨256, true, (2101/10000)⟩, ⟨57, true, (179919/1000000)⟩, ⟨46, true, (131257/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 27, [51, 85, 36, 47, 53, 43, 64], ⟨278, true, (83573/500000)⟩⟩, ⟨.polynomial 28, [15, 108, 103], ⟨24, true, (5417/15625)⟩⟩, ⟨.polynomial 29, [24, 106, 3], ⟨39, true, (461807/1000000)⟩⟩, ⟨.polynomial 30, [10, 108, 21], ⟨14, true, (10641/25000)⟩⟩, ⟨.polynomial 33, [110, 109, 20], ⟨15, true, (349477/1000000)⟩⟩, ⟨.polynomial 34, [111, 109, 9], ⟨59, true, (45907/125000)⟩⟩, ⟨.polynomial 66, [12, 18, 6], ⟨58, true, (227857/500000)⟩⟩, ⟨.polynomial 37, [15, 107, 99], ⟨123, true, (183549/500000)⟩⟩]
def state43 : List Endpoint := [⟨123, true, (183549/500000)⟩, ⟨58, true, (227857/500000)⟩, ⟨59, true, (45907/125000)⟩, ⟨15, true, (349477/1000000)⟩, ⟨14, true, (10641/25000)⟩, ⟨39, true, (461807/1000000)⟩, ⟨24, true, (5417/15625)⟩, ⟨278, true, (83573/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 77, [13, 108, 24], ⟨125, true, (466577/1000000)⟩⟩, ⟨.polynomial 67, [110, 8, 9], ⟨258, true, (45407/125000)⟩⟩, ⟨.polynomial 39, [30, 53, 95], ⟨148, true, (391919/1000000)⟩⟩, ⟨.polynomial 40, [96, 20, 95], ⟨189, true, (337/1000)⟩⟩, ⟨.polynomial 42, [58, 94], ⟨279, true, (191537/1000000)⟩⟩, ⟨.polynomial 68, [44, 85], ⟨234, true, (81183/500000)⟩⟩, ⟨.polynomial 44, [3, 74], ⟨489, true, (80511/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [98, 117, 122, 29, 11, 51], ⟨147, true, (173687/1000000)⟩⟩]
def state44 : List Endpoint := [⟨147, true, (173687/1000000)⟩, ⟨489, true, (80511/500000)⟩, ⟨234, true, (81183/500000)⟩, ⟨279, true, (191537/1000000)⟩, ⟨189, true, (337/1000)⟩, ⟨148, true, (391919/1000000)⟩, ⟨258, true, (45407/125000)⟩, ⟨125, true, (466577/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [99, 118, 123, 30, 10, 57, 104], ⟨579, true, (32433/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [99, 115, 121, 128, 126, 48, 44], ⟨356, true, (202127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [100, 116, 122, 129, 39, 48, 106], ⟨456, true, (156789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [100, 38, 126, 127, 14, 113, 109], ⟨157, true, (217293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [101, 39, 127, 128, 126, 2, 1], ⟨567, true, (148423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [101, 113, 126, 43, 33, 68, 106], ⟨678, true, (26963/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [102, 114, 127, 44, 59, 48, 10], ⟨689, true, (185603/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [99, 39, 128, 129, 21, 53, 59], ⟨246, true, (373731/1000000)⟩⟩]
def state45 : List Endpoint := [⟨246, true, (373731/1000000)⟩, ⟨689, true, (185603/500000)⟩, ⟨678, true, (26963/250000)⟩, ⟨567, true, (148423/1000000)⟩, ⟨157, true, (217293/1000000)⟩, ⟨456, true, (156789/1000000)⟩, ⟨356, true, (202127/500000)⟩, ⟨579, true, (32433/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨246, true, (373731/1000000)⟩, ⟨689, true, (185603/500000)⟩, ⟨678, true, (26963/250000)⟩, ⟨567, true, (148423/1000000)⟩, ⟨157, true, (217293/1000000)⟩, ⟨356, true, (202127/500000)⟩, ⟨579, true, (32433/200000)⟩, ⟨147, true, (173687/1000000)⟩, ⟨489, true, (80511/500000)⟩, ⟨234, true, (81183/500000)⟩, ⟨279, true, (191537/1000000)⟩, ⟨189, true, (337/1000)⟩, ⟨258, true, (45407/125000)⟩, ⟨125, true, (466577/1000000)⟩, ⟨123, true, (183549/500000)⟩, ⟨58, true, (227857/500000)⟩, ⟨59, true, (45907/125000)⟩, ⟨14, true, (10641/25000)⟩, ⟨39, true, (461807/1000000)⟩, ⟨24, true, (5417/15625)⟩, ⟨278, true, (83573/500000)⟩, ⟨578, true, (10311/100000)⟩, ⟨369, true, (40387/200000)⟩, ⟨168, true, (8089/62500)⟩, ⟨479, true, (165567/1000000)⟩, ⟨569, true, (22657/125000)⟩, ⟨256, true, (2101/10000)⟩, ⟨46, true, (131257/1000000)⟩, ⟨236, true, (90549/500000)⟩, ⟨179, true, (151/1000)⟩, ⟨138, true, (48063/250000)⟩, ⟨38, true, (123143/1000000)⟩, ⟨149, true, (63567/500000)⟩, ⟨156, true, (163477/1000000)⟩, ⟨146, true, (201383/1000000)⟩, ⟨28, true, (123047/1000000)⟩, ⟨468, true, (85251/250000)⟩, ⟨389, true, (6047/20000)⟩, ⟨245, true, (151011/500000)⟩, ⟨124, true, (720967/1000000)⟩, ⟨89, true, (89731/125000)⟩, ⟨249, true, (460377/1000000)⟩, ⟨239, true, (255357/1000000)⟩, ⟨289, true, (460337/1000000)⟩, ⟨367, true, (36333/250000)⟩, ⟨127, true, (70349/200000)⟩, ⟨457, true, (58011/500000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨249, false, (5210528331/6250000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨349, true, (181906977513/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 37, 39, 40, 42, 47, 49, 50, 54, 60, 61, 62, 63, 64, 66, 68, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [64, 33, 93, 94, 95, 46, 7], ⟨467, true, (107949/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [63, 26, 93, 95, 98, 19], ⟨36, true, (83481/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [64, 27, 94, 96, 17, 42], ⟨68, true, (35801/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [65, 28, 95, 97, 38, 15, 46], ⟨268, true, (211133/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 84, 92, 32, 45, 87, 36], ⟨469, true, (105957/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [66, 85, 93, 33, 18, 87], ⟨156, true, (8177/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 13, 51, 96, 15, 91], ⟨347, true, (25097/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 31, 17, 97, 98, 91, 44], ⟨378, true, (116353/1000000)⟩⟩]
def state46 : List Endpoint := [⟨378, true, (116353/1000000)⟩, ⟨347, true, (25097/250000)⟩, ⟨156, true, (8177/50000)⟩, ⟨469, true, (105957/500000)⟩, ⟨268, true, (211133/1000000)⟩, ⟨68, true, (35801/200000)⟩, ⟨36, true, (83481/500000)⟩, ⟨467, true, (107949/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [64, 29, 28, 97, 107, 102, 5], ⟨67, true, (25797/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [63, 83, 95, 97, 100, 39, 46], ⟨368, true, (77269/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 82, 20, 30, 48, 87, 86], ⟨457, true, (4641/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [62, 35, 90, 4, 25, 50, 98], ⟨127, true, (21987/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 36, 91, 5, 92, 46, 86], ⟨167, true, (4247/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [60, 16, 57, 94, 97, 90, 49], ⟨478, true, (25059/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [63, 87, 35, 18, 19, 94, 4], ⟨367, true, (145403/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [63, 87, 44, 88, 29, 106, 57], ⟨237, true, (40087/250000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (40087/250000)⟩, ⟨367, true, (145403/1000000)⟩, ⟨478, true, (25059/200000)⟩, ⟨167, true, (4247/40000)⟩, ⟨127, true, (21987/62500)⟩, ⟨457, true, (4641/40000)⟩, ⟨368, true, (77269/500000)⟩, ⟨67, true, (25797/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨237, true, (40087/250000)⟩, ⟨367, true, (145403/1000000)⟩, ⟨478, true, (25059/200000)⟩, ⟨167, true, (4247/40000)⟩, ⟨127, true, (21987/62500)⟩, ⟨457, true, (4641/40000)⟩, ⟨67, true, (25797/250000)⟩, ⟨378, true, (116353/1000000)⟩, ⟨347, true, (25097/250000)⟩, ⟨156, true, (8177/50000)⟩, ⟨469, true, (105957/500000)⟩, ⟨268, true, (211133/1000000)⟩, ⟨68, true, (35801/200000)⟩, ⟨36, true, (83481/500000)⟩, ⟨467, true, (107949/1000000)⟩, ⟨246, true, (373731/1000000)⟩, ⟨689, true, (185603/500000)⟩, ⟨678, true, (26963/250000)⟩, ⟨579, true, (32433/200000)⟩, ⟨489, true, (80511/500000)⟩, ⟨234, true, (81183/500000)⟩, ⟨189, true, (337/1000)⟩, ⟨123, true, (183549/500000)⟩, ⟨59, true, (45907/125000)⟩, ⟨14, true, (10641/25000)⟩, ⟨24, true, (5417/15625)⟩, ⟨369, true, (40387/200000)⟩, ⟨168, true, (8089/62500)⟩, ⟨256, true, (2101/10000)⟩, ⟨46, true, (131257/1000000)⟩, ⟨38, true, (123143/1000000)⟩, ⟨149, true, (63567/500000)⟩, ⟨89, true, (89731/125000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨125, false, (102369095099/125000000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨48, false, (738163/1000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨24, false, (613942745349/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 25, 27, 30, 32, 33, 35, 38, 39, 42, 43, 47, 48, 56, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 46, [32, 55], ⟨289, true, (115117/250000)⟩⟩, ⟨.polynomial 47, [23, 41], ⟨239, true, (7981/31250)⟩⟩, ⟨.polynomial 48, [8, 19], ⟨89, true, (71789/100000)⟩⟩, ⟨.polynomial 49, [17, 6], ⟨124, true, (360487/500000)⟩⟩, ⟨.polynomial 51, [17, 80, 30], ⟨39, true, (461897/1000000)⟩⟩, ⟨.polynomial 0, [34, 81, 15], ⟨49, true, (436171/1000000)⟩⟩, ⟨.polynomial 52, [83, 12, 9], ⟨17, true, (302363/1000000)⟩⟩, ⟨.polynomial 71, [84, 19, 34], ⟨18, true, (401429/1000000)⟩⟩]
def state48 : List Endpoint := [⟨18, true, (401429/1000000)⟩, ⟨17, true, (302363/1000000)⟩, ⟨49, true, (436171/1000000)⟩, ⟨39, true, (461897/1000000)⟩, ⟨124, true, (360487/500000)⟩, ⟨89, true, (71789/100000)⟩, ⟨239, true, (7981/31250)⟩, ⟨289, true, (115117/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 53, [8, 81, 74], ⟨235, true, (86587/250000)⟩⟩, ⟨.polynomial 54, [83, 82, 14], ⟨245, true, (12081/40000)⟩⟩, ⟨.polynomial 78, [38, 82, 19], ⟨125, true, (5833/12500)⟩⟩, ⟨.polynomial 72, [83, 22, 38], ⟨128, true, (433557/1000000)⟩⟩, ⟨.polynomial 55, [78, 76, 30], ⟨359, true, (69633/200000)⟩⟩, ⟨.polynomial 56, [20, 77, 70], ⟨389, true, (302353/1000000)⟩⟩, ⟨.polynomial 73, [28, 16, 31], ⟨468, true, (42637/125000)⟩⟩, ⟨.polynomial 1, [99, 38, 97, 96, 67], ⟨25, true, (64117/250000)⟩⟩]
def state49 : List Endpoint := [⟨25, true, (64117/250000)⟩, ⟨468, true, (42637/125000)⟩, ⟨389, true, (302353/1000000)⟩, ⟨359, true, (69633/200000)⟩, ⟨128, true, (433557/1000000)⟩, ⟨125, true, (5833/12500)⟩, ⟨245, true, (12081/40000)⟩, ⟨235, true, (86587/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 2, [100, 13, 98, 46, 68], ⟨28, true, (61541/500000)⟩⟩, ⟨.polynomial 3, [98, 93, 12, 95, 64], ⟨36, true, (2609/15625)⟩⟩, ⟨.polynomial 59, [43, 81, 42, 8, 62], ⟨45, true, (100683/500000)⟩⟩, ⟨.polynomial 6, [43, 93, 98, 15, 75], ⟨147, true, (173689/1000000)⟩⟩, ⟨.polynomial 7, [16, 85, 92, 89, 66], ⟨146, true, (25173/125000)⟩⟩, ⟨.polynomial 79, [43, 52, 92, 90, 65], ⟨139, true, (257421/1000000)⟩⟩, ⟨.polynomial 8, [11, 87, 94, 89, 68], ⟨156, true, (163549/1000000)⟩⟩, ⟨.polynomial 11, [102, 27, 16, 97, 59], ⟨27, true, (2511/15625)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (2511/15625)⟩, ⟨156, true, (163549/1000000)⟩, ⟨139, true, (257421/1000000)⟩, ⟨146, true, (25173/125000)⟩, ⟨147, true, (173689/1000000)⟩, ⟨45, true, (100683/500000)⟩, ⟨36, true, (2609/15625)⟩, ⟨28, true, (61541/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 12, [7, 10, 21, 99, 63], ⟨38, true, (3079/25000)⟩⟩, ⟨.polynomial 13, [17, 82, 22, 83, 59], ⟨78, true, (172719/1000000)⟩⟩, ⟨.polynomial 74, [101, 47, 14, 12, 65], ⟨138, true, (96197/500000)⟩⟩, ⟨.polynomial 61, [50, 46, 24, 88, 77], ⟨589, true, (160721/1000000)⟩⟩, ⟨.polynomial 15, [86, 22, 85, 52, 49, 107, 79], ⟨179, true, (37759/250000)⟩⟩, ⟨.polynomial 16, [51, 107, 94, 13, 101, 110, 78], ⟨236, true, (90553/500000)⟩⟩, ⟨.polynomial 17, [20, 107, 93, 113, 26, 108, 73], ⟨46, true, (65629/500000)⟩⟩, ⟨.polynomial 18, [21, 24, 94, 7, 20, 110, 75], ⟨57, true, (8999/50000)⟩⟩]
def state51 : List Endpoint := [⟨57, true, (8999/50000)⟩, ⟨46, true, (65629/500000)⟩, ⟨236, true, (90553/500000)⟩, ⟨179, true, (37759/250000)⟩, ⟨589, true, (160721/1000000)⟩, ⟨138, true, (96197/500000)⟩, ⟨78, true, (172719/1000000)⟩, ⟨38, true, (3079/25000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 75, [13, 102, 93, 115, 55, 47, 82], ⟨256, true, (42033/200000)⟩⟩, ⟨.polynomial 22, [111, 11, 109, 100, 56, 98, 86], ⟨569, true, (90633/500000)⟩⟩, ⟨.polynomial 62, [6, 113, 31, 39, 57, 36, 82], ⟨479, true, (165617/1000000)⟩⟩, ⟨.polynomial 25, [10, 94, 21, 112, 32, 100, 87], ⟨168, true, (129431/1000000)⟩⟩, ⟨.polynomial 76, [58, 52, 9, 106, 111, 95, 77], ⟨369, true, (12627/62500)⟩⟩, ⟨.polynomial 65, [18, 94, 98, 11, 60, 39, 87], ⟨578, true, (51577/500000)⟩⟩, ⟨.polynomial 27, [58, 96, 34, 45, 60, 40, 76], ⟨278, true, (41799/250000)⟩⟩, ⟨.polynomial 28, [15, 118, 113], ⟨24, true, (21669/62500)⟩⟩]
def state52 : List Endpoint := [⟨24, true, (21669/62500)⟩, ⟨278, true, (41799/250000)⟩, ⟨578, true, (51577/500000)⟩, ⟨369, true, (12627/62500)⟩, ⟨168, true, (129431/1000000)⟩, ⟨479, true, (165617/1000000)⟩, ⟨569, true, (90633/500000)⟩, ⟨256, true, (42033/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨24, true, (21669/62500)⟩, ⟨278, true, (41799/250000)⟩, ⟨578, true, (51577/500000)⟩, ⟨369, true, (12627/62500)⟩, ⟨168, true, (129431/1000000)⟩, ⟨479, true, (165617/1000000)⟩, ⟨569, true, (90633/500000)⟩, ⟨256, true, (42033/200000)⟩, ⟨57, true, (8999/50000)⟩, ⟨46, true, (65629/500000)⟩, ⟨236, true, (90553/500000)⟩, ⟨179, true, (37759/250000)⟩, ⟨138, true, (96197/500000)⟩, ⟨78, true, (172719/1000000)⟩, ⟨38, true, (3079/25000)⟩, ⟨156, true, (163549/1000000)⟩, ⟨146, true, (25173/125000)⟩, ⟨147, true, (173689/1000000)⟩, ⟨45, true, (100683/500000)⟩, ⟨36, true, (2609/15625)⟩, ⟨28, true, (61541/500000)⟩, ⟨468, true, (42637/125000)⟩, ⟨389, true, (302353/1000000)⟩, ⟨359, true, (69633/200000)⟩, ⟨245, true, (12081/40000)⟩, ⟨235, true, (86587/250000)⟩, ⟨124, true, (360487/500000)⟩, ⟨89, true, (71789/100000)⟩, ⟨239, true, (7981/31250)⟩, ⟨289, true, (115117/250000)⟩, ⟨367, true, (145403/1000000)⟩, ⟨478, true, (25059/200000)⟩, ⟨167, true, (4247/40000)⟩, ⟨127, true, (21987/62500)⟩, ⟨457, true, (4641/40000)⟩, ⟨378, true, (116353/1000000)⟩, ⟨347, true, (25097/250000)⟩, ⟨149, true, (63567/500000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨158, false, (201886246363/250000000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨129, false, (11659343617/25000000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨34, false, (404058582633/500000000000)⟩, ⟨29, false, (740317141/1600000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (124177827933/500000000000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 36, 37, 38, 39, 41, 42, 43, 44, 45, 47, 48, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [19, 78, 3], ⟨39, true, (57751/125000)⟩⟩, ⟨.polynomial 30, [10, 80, 17], ⟨14, true, (212821/500000)⟩⟩, ⟨.polynomial 33, [82, 81, 17], ⟨15, true, (349549/1000000)⟩⟩, ⟨.polynomial 34, [83, 81, 9], ⟨59, true, (183633/500000)⟩⟩, ⟨.polynomial 66, [12, 17, 6], ⟨58, true, (455853/1000000)⟩⟩, ⟨.polynomial 37, [15, 79, 72], ⟨123, true, (183553/500000)⟩⟩, ⟨.polynomial 77, [13, 80, 21], ⟨125, true, (233357/500000)⟩⟩, ⟨.polynomial 67, [82, 8, 9], ⟨258, true, (7267/20000)⟩⟩]
def state53 : List Endpoint := [⟨258, true, (7267/20000)⟩, ⟨125, true, (233357/500000)⟩, ⟨123, true, (183553/500000)⟩, ⟨58, true, (455853/1000000)⟩, ⟨59, true, (183633/500000)⟩, ⟨15, true, (349549/1000000)⟩, ⟨14, true, (212821/500000)⟩, ⟨39, true, (57751/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 39, [25, 39, 68], ⟨148, true, (24499/62500)⟩⟩, ⟨.polynomial 40, [69, 20, 68], ⟨189, true, (84259/250000)⟩⟩, ⟨.polynomial 68, [35, 59], ⟨234, true, (32477/200000)⟩⟩, ⟨.polynomial 44, [2, 50], ⟨489, true, (161049/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [70, 84, 90, 97, 95, 37, 35], ⟨356, true, (6317/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [71, 85, 91, 98, 31, 37, 76], ⟨456, true, (156793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [71, 50, 95, 96, 11, 83, 79], ⟨157, true, (217309/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [72, 51, 96, 97, 95, 2, 1], ⟨567, true, (148429/1000000)⟩⟩]
def state54 : List Endpoint := [⟨567, true, (148429/1000000)⟩, ⟨157, true, (217309/1000000)⟩, ⟨456, true, (156793/1000000)⟩, ⟨356, true, (6317/15625)⟩, ⟨489, true, (161049/1000000)⟩, ⟨234, true, (32477/200000)⟩, ⟨189, true, (84259/250000)⟩, ⟨148, true, (24499/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 83, 95, 35, 29, 51, 76], ⟨678, true, (107857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [73, 84, 96, 36, 44, 39, 7], ⟨689, true, (371229/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [71, 33, 97, 98, 18, 42, 44], ⟨246, true, (373743/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [72, 34, 98, 99, 100, 53, 36], ⟨467, true, (2159/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [71, 26, 98, 100, 103, 19], ⟨36, true, (10437/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [72, 27, 99, 101, 16, 48], ⟨68, true, (179033/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [73, 28, 100, 102, 42, 14, 51], ⟨268, true, (26399/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [73, 90, 97, 33, 16, 92], ⟨156, true, (4089/25000)⟩⟩]
def state55 : List Endpoint := [⟨156, true, (4089/25000)⟩, ⟨268, true, (26399/125000)⟩, ⟨68, true, (179033/1000000)⟩, ⟨36, true, (10437/62500)⟩, ⟨467, true, (2159/20000)⟩, ⟨246, true, (373743/1000000)⟩, ⟨689, true, (371229/1000000)⟩, ⟨678, true, (107857/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [72, 41, 57, 100, 13, 95], ⟨347, true, (12549/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [72, 27, 26, 100, 110, 105, 3], ⟨67, true, (103191/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [71, 87, 98, 100, 103, 38, 48], ⟨368, true, (154567/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 32, 93, 2, 21, 53, 100], ⟨127, true, (351801/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [66, 12, 58, 96, 98, 92, 49], ⟨478, true, (125307/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [69, 89, 31, 14, 16, 96, 2], ⟨367, true, (18177/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [69, 89, 41, 90, 24, 107, 58], ⟨237, true, (80177/500000)⟩⟩, ⟨.polynomial 48, [5, 14], ⟨89, true, (358949/500000)⟩⟩]
def state56 : List Endpoint := [⟨89, true, (358949/500000)⟩, ⟨237, true, (80177/500000)⟩, ⟨367, true, (18177/125000)⟩, ⟨478, true, (125307/1000000)⟩, ⟨127, true, (351801/1000000)⟩, ⟨368, true, (154567/1000000)⟩, ⟨67, true, (103191/1000000)⟩, ⟨347, true, (12549/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨89, true, (358949/500000)⟩, ⟨237, true, (80177/500000)⟩, ⟨367, true, (18177/125000)⟩, ⟨478, true, (125307/1000000)⟩, ⟨127, true, (351801/1000000)⟩, ⟨67, true, (103191/1000000)⟩, ⟨156, true, (4089/25000)⟩, ⟨268, true, (26399/125000)⟩, ⟨68, true, (179033/1000000)⟩, ⟨36, true, (10437/62500)⟩, ⟨467, true, (2159/20000)⟩, ⟨246, true, (373743/1000000)⟩, ⟨689, true, (371229/1000000)⟩, ⟨678, true, (107857/1000000)⟩, ⟨567, true, (148429/1000000)⟩, ⟨489, true, (161049/1000000)⟩, ⟨234, true, (32477/200000)⟩, ⟨189, true, (84259/250000)⟩, ⟨123, true, (183553/500000)⟩, ⟨59, true, (183633/500000)⟩, ⟨14, true, (212821/500000)⟩, ⟨24, true, (21669/62500)⟩, ⟨369, true, (12627/62500)⟩, ⟨168, true, (129431/1000000)⟩, ⟨256, true, (42033/200000)⟩, ⟨38, true, (3079/25000)⟩, ⟨147, true, (173689/1000000)⟩, ⟨389, true, (302353/1000000)⟩, ⟨245, true, (12081/40000)⟩, ⟨167, true, (4247/40000)⟩, ⟨457, true, (4641/40000)⟩, ⟨378, true, (116353/1000000)⟩, ⟨149, true, (63567/500000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨134, false, (108393/125000)⟩, ⟨289, false, (5276528489/6250000000)⟩, ⟨128, false, (201465609589/250000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨58, false, (435508933063/500000000000)⟩, ⟨15, false, (161289232539/250000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨39, false, (41078346199/50000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 26, 28, 30, 32, 35, 36, 39, 46, 49, 54, 56, 64, 66, 67, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [10, 29], ⟨124, true, (28839/40000)⟩⟩, ⟨.polynomial 51, [10, 70, 23], ⟨39, true, (57753/125000)⟩⟩, ⟨.polynomial 52, [72, 7, 31], ⟨17, true, (151183/500000)⟩⟩, ⟨.polynomial 71, [73, 11, 26], ⟨18, true, (50183/125000)⟩⟩, ⟨.polynomial 53, [5, 70, 63], ⟨235, true, (173177/500000)⟩⟩, ⟨.polynomial 78, [29, 70, 11], ⟨125, true, (18669/40000)⟩⟩, ⟨.polynomial 72, [71, 13, 29], ⟨128, true, (433623/1000000)⟩⟩, ⟨.polynomial 73, [17, 10, 20], ⟨468, true, (170557/500000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (170557/500000)⟩, ⟨128, true, (433623/1000000)⟩, ⟨125, true, (18669/40000)⟩, ⟨235, true, (173177/500000)⟩, ⟨18, true, (50183/125000)⟩, ⟨17, true, (151183/500000)⟩, ⟨39, true, (57753/125000)⟩, ⟨124, true, (28839/40000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 1, [84, 27, 82, 81, 56], ⟨25, true, (256469/1000000)⟩⟩, ⟨.polynomial 2, [85, 9, 83, 34, 57], ⟨28, true, (123089/1000000)⟩⟩, ⟨.polynomial 3, [83, 79, 8, 81, 54], ⟨36, true, (33399/200000)⟩⟩, ⟨.polynomial 59, [32, 67, 31, 39, 52], ⟨45, true, (201369/1000000)⟩⟩, ⟨.polynomial 79, [30, 44, 76, 74, 53], ⟨139, true, (128711/500000)⟩⟩, ⟨.polynomial 8, [7, 71, 78, 73, 56], ⟨156, true, (81781/500000)⟩⟩, ⟨.polynomial 11, [86, 18, 11, 81, 49], ⟨27, true, (160707/1000000)⟩⟩, ⟨.polynomial 12, [5, 42, 15, 83, 53], ⟨38, true, (30791/250000)⟩⟩]
def state58 : List Endpoint := [⟨38, true, (30791/250000)⟩, ⟨27, true, (160707/1000000)⟩, ⟨156, true, (81781/500000)⟩, ⟨139, true, (128711/500000)⟩, ⟨45, true, (201369/1000000)⟩, ⟨36, true, (33399/200000)⟩, ⟨28, true, (123089/1000000)⟩, ⟨25, true, (256469/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [12, 66, 16, 67, 50], ⟨78, true, (6909/40000)⟩⟩, ⟨.polynomial 74, [85, 34, 10, 44, 55], ⟨138, true, (96211/500000)⟩⟩, ⟨.polynomial 61, [37, 33, 18, 72, 65], ⟨589, true, (160737/1000000)⟩⟩, ⟨.polynomial 16, [37, 90, 77, 10, 84, 92, 65], ⟨236, true, (181107/1000000)⟩⟩, ⟨.polynomial 18, [48, 17, 76, 5, 14, 92, 61], ⟨57, true, (179991/1000000)⟩⟩, ⟨.polynomial 75, [9, 84, 75, 96, 40, 32, 68], ⟨256, true, (8407/40000)⟩⟩, ⟨.polynomial 22, [93, 9, 91, 82, 41, 80, 71], ⟨569, true, (181267/1000000)⟩⟩, ⟨.polynomial 62, [4, 95, 23, 53, 42, 26, 68], ⟨479, true, (82813/500000)⟩⟩]
def state59 : List Endpoint := [⟨479, true, (82813/500000)⟩, ⟨569, true, (181267/1000000)⟩, ⟨256, true, (8407/40000)⟩, ⟨57, true, (179991/1000000)⟩, ⟨236, true, (181107/1000000)⟩, ⟨589, true, (160737/1000000)⟩, ⟨138, true, (96211/500000)⟩, ⟨78, true, (6909/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 25, [8, 76, 51, 94, 24, 82, 72], ⟨168, true, (16179/125000)⟩⟩, ⟨.polynomial 76, [43, 37, 7, 88, 93, 77, 64], ⟨369, true, (4041/20000)⟩⟩, ⟨.polynomial 65, [14, 76, 80, 9, 45, 29, 73], ⟨578, true, (51581/500000)⟩⟩, ⟨.polynomial 27, [43, 78, 26, 58, 45, 30, 64], ⟨278, true, (41801/250000)⟩⟩, ⟨.polynomial 29, [17, 97, 2], ⟨39, true, (92409/200000)⟩⟩, ⟨.polynomial 34, [100, 98, 6], ⟨59, true, (367267/1000000)⟩⟩, ⟨.polynomial 66, [9, 13, 3], ⟨58, true, (227939/500000)⟩⟩, ⟨.polynomial 37, [11, 96, 89], ⟨123, true, (367107/1000000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (367107/1000000)⟩, ⟨58, true, (227939/500000)⟩, ⟨59, true, (367267/1000000)⟩, ⟨39, true, (92409/200000)⟩, ⟨278, true, (41801/250000)⟩, ⟨578, true, (51581/500000)⟩, ⟨369, true, (4041/20000)⟩, ⟨168, true, (16179/125000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨123, true, (367107/1000000)⟩, ⟨58, true, (227939/500000)⟩, ⟨59, true, (367267/1000000)⟩, ⟨39, true, (92409/200000)⟩, ⟨278, true, (41801/250000)⟩, ⟨578, true, (51581/500000)⟩, ⟨369, true, (4041/20000)⟩, ⟨168, true, (16179/125000)⟩, ⟨479, true, (82813/500000)⟩, ⟨569, true, (181267/1000000)⟩, ⟨256, true, (8407/40000)⟩, ⟨236, true, (181107/1000000)⟩, ⟨78, true, (6909/40000)⟩, ⟨156, true, (81781/500000)⟩, ⟨139, true, (128711/500000)⟩, ⟨45, true, (201369/1000000)⟩, ⟨36, true, (33399/200000)⟩, ⟨468, true, (170557/500000)⟩, ⟨235, true, (173177/500000)⟩, ⟨124, true, (28839/40000)⟩, ⟨89, true, (358949/500000)⟩, ⟨367, true, (18177/125000)⟩, ⟨127, true, (351801/1000000)⟩, ⟨467, true, (2159/20000)⟩, ⟨567, true, (148429/1000000)⟩, ⟨147, true, (173689/1000000)⟩, ⟨245, true, (12081/40000)⟩, ⟨167, true, (4247/40000)⟩, ⟨378, true, (116353/1000000)⟩, ⟨356, false, (714157/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨349, false, (95629424291/125000000000)⟩, ⟨258, false, (785069752193/1000000000000)⟩, ⟨124, false, (108393/125000)⟩, ⟨245, false, (543364578147/1000000000000)⟩, ⟨123, false, (39073617033/62500000000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (632799/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (632799/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 19, 20, 21, 24, 27, 31, 32, 34, 36, 42, 46, 58, 60, 61, 63, 65, 66, 67, 68, 72, 73, 74, 75, 76, 79, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [10, 54, 13], ⟨125, true, (466737/1000000)⟩⟩, ⟨.polynomial 68, [19, 36], ⟨234, true, (40597/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [41, 49, 61, 18, 14, 30, 43], ⟨678, true, (53929/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [40, 12, 61, 63, 65, 6], ⟨36, true, (83499/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [41, 13, 62, 64, 5, 24], ⟨68, true, (89519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [41, 52, 59, 16, 4, 54], ⟨156, true, (40891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [40, 31, 28, 62, 4, 57], ⟨347, true, (100393/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [40, 12, 11, 62, 71, 67, 2], ⟨67, true, (12899/125000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (12899/125000)⟩, ⟨347, true, (100393/1000000)⟩, ⟨156, true, (40891/250000)⟩, ⟨68, true, (89519/500000)⟩, ⟨36, true, (83499/500000)⟩, ⟨678, true, (53929/500000)⟩, ⟨234, true, (40597/250000)⟩, ⟨125, true, (466737/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [40, 16, 54, 1, 8, 27, 61], ⟨127, true, (175901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [38, 33, 30, 57, 59, 53, 26], ⟨478, true, (12531/100000)⟩⟩, ⟨.polynomial 48, [2, 7], ⟨89, true, (7179/10000)⟩⟩, ⟨.polynomial 51, [7, 69, 17], ⟨39, true, (14439/31250)⟩⟩, ⟨.polynomial 52, [71, 4, 39], ⟨17, true, (302367/1000000)⟩⟩, ⟨.polynomial 71, [72, 8, 20], ⟨18, true, (40147/100000)⟩⟩, ⟨.polynomial 78, [24, 68, 8], ⟨125, true, (466739/1000000)⟩⟩, ⟨.polynomial 3, [77, 73, 3, 75, 52], ⟨36, true, (166999/1000000)⟩⟩]
def state62 : List Endpoint := [⟨36, true, (166999/1000000)⟩, ⟨125, true, (466739/1000000)⟩, ⟨18, true, (40147/100000)⟩, ⟨17, true, (302367/1000000)⟩, ⟨39, true, (14439/31250)⟩, ⟨89, true, (7179/10000)⟩, ⟨478, true, (12531/100000)⟩, ⟨127, true, (175901/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨36, true, (166999/1000000)⟩, ⟨125, true, (466739/1000000)⟩, ⟨18, true, (40147/100000)⟩, ⟨17, true, (302367/1000000)⟩, ⟨89, true, (7179/10000)⟩, ⟨478, true, (12531/100000)⟩, ⟨127, true, (175901/500000)⟩, ⟨67, true, (12899/125000)⟩, ⟨123, true, (367107/1000000)⟩, ⟨59, true, (367267/1000000)⟩, ⟨168, true, (16179/125000)⟩, ⟨139, true, (128711/500000)⟩, ⟨45, true, (201369/1000000)⟩, ⟨467, true, (2159/20000)⟩, ⟨245, true, (12081/40000)⟩, ⟨378, true, (116353/1000000)⟩, ⟨189, false, (37668349643/62500000000)⟩, ⟨147, false, (1183/3125)⟩, ⟨124, false, (108393/125000)⟩, ⟨59, false, (30485437101/50000000000)⟩, ⟨49, false, (195835297073/250000000000)⟩, ⟨13, false, (161289232539/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (16607/125000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (632799/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 16, 18, 23, 30, 31, 39, 42, 44, 46, 47, 50, 53, 54, 55, 56, 57, 58, 59, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 11, [40, 6, 3, 35, 17], ⟨27, true, (40177/250000)⟩⟩, ⟨.polynomial 13, [3, 23, 5, 24, 17], ⟨78, true, (86363/500000)⟩⟩, ⟨.polynomial 18, [16, 5, 28, 1, 3, 42, 20], ⟨57, true, (179993/1000000)⟩⟩, ⟨.polynomial 22, [42, 14, 40, 32, 12, 30, 24], ⟨569, true, (45317/250000)⟩⟩, ⟨.polynomial 65, [16, 26, 29, 2, 13, 9, 24], ⟨578, true, (25791/250000)⟩⟩, ⟨.polynomial 34, [44, 42, 1], ⟨59, true, (91817/250000)⟩⟩, ⟨.polynomial 66, [3, 4, 1], ⟨58, true, (455883/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [26, 3, 44, 46, 0, 11], ⟨68, true, (179039/1000000)⟩⟩]
def state63 : List Endpoint := [⟨68, true, (179039/1000000)⟩, ⟨58, true, (455883/1000000)⟩, ⟨59, true, (91817/250000)⟩, ⟨578, true, (25791/250000)⟩, ⟨569, true, (45317/250000)⟩, ⟨57, true, (179993/1000000)⟩, ⟨78, true, (86363/500000)⟩, ⟨27, true, (40177/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 71, [46, 0, 18], ⟨18, true, (401471/1000000)⟩⟩, ⟨.polynomial 13, [0, 31, 13, 32, 25], ⟨78, true, (172727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [31, 37, 48, 10, 0, 25, 33], ⟨678, true, (107859/1000000)⟩⟩, ⟨.polynomial 48, [18, 0], ⟨89, true, (717901/1000000)⟩⟩, ⟨.polynomial 73, [25, 17, 1], ⟨468, true, (341119/1000000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (341119/1000000)⟩, ⟨89, true, (717901/1000000)⟩, ⟨678, true, (107859/1000000)⟩, ⟨78, true, (172727/1000000)⟩, ⟨18, true, (401471/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-717901/1000000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-91817/250000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-367107/1000000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-341119/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor25 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (717901/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((717901/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (91817/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((91817/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (367107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((367107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (341119/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((341119/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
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
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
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
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation24.terms (by simpa [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((8213/62500),(197137/500000)), ((5177/31250),(449443/1000000)), ((158551/250000),(174673/200000)), ((158551/250000),(865781/1000000)), ((158551/250000),(174673/200000)), ((158551/250000),(865781/1000000)), ((153689/1000000),(357181/1000000)), ((195189/500000),(30359/50000)), ((121833/250000),(195101/250000)), ((61073/125000),(167361/250000)), ((826369/1000000),1), ((131401/1000000),(92583/200000)), ((22559/125000),(225329/500000)), ((21229/25000),1)]

def box0 : Box := [((12899/100000),(3189/8000)), ((154107/1000000),(450663/1000000)), ((632799/1000000),(436989/500000)), ((632799/1000000),(108393/125000)), ((632799/1000000),(437007/500000)), ((632799/1000000),(108393/125000)), ((76271/500000),(74271/200000)), ((96723/250000),(609743/1000000)), ((19209/40000),(781069/1000000)), ((61073/125000),(671787/1000000)), ((824211/1000000),1), ((129183/1000000),(466747/1000000)), ((179387/1000000),(452357/1000000)), ((423443/500000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(154107/1000000)⟩, ⟨1,10,true,(824211/1000000)⟩, ⟨1,13,true,(423443/500000)⟩, ⟨2,12,false,(452357/1000000)⟩, ⟨3,11,true,(129183/1000000)⟩, ⟨4,1,false,(450663/1000000)⟩, ⟨5,12,true,(179387/1000000)⟩, ⟨6,2,false,(436989/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((12899/100000),(396867/1000000)), ((154107/1000000),(450663/1000000)), ((632799/1000000),(436989/500000)), ((633359/1000000),(108393/125000)), ((632799/1000000),(437007/500000)), ((632799/1000000),(216529/250000)), ((76271/500000),(74271/200000)), ((387413/1000000),(608537/1000000)), ((120247/250000),(781069/1000000)), ((61073/125000),(335593/500000)), ((824211/1000000),1), ((129183/1000000),(29039/62500)), ((179387/1000000),(452357/1000000)), ((423443/500000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(216529/250000)⟩, ⟨8,11,false,(29039/62500)⟩, ⟨9,7,false,(608537/1000000)⟩, ⟨10,0,false,(396867/1000000)⟩, ⟨10,7,true,(387413/1000000)⟩, ⟨11,3,true,(633359/1000000)⟩, ⟨11,9,false,(335593/500000)⟩, ⟨12,8,true,(120247/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((129189/1000000),(396867/1000000)), ((154107/1000000),(450663/1000000)), ((632799/1000000),(436901/500000)), ((633359/1000000),(216529/250000)), ((632799/1000000),(436989/500000)), ((633359/1000000),(216529/250000)), ((76437/500000),(179347/500000)), ((387413/1000000),(608537/1000000)), ((120247/250000),(781003/1000000)), ((61073/125000),(335593/500000)), ((824211/1000000),1), ((129183/1000000),(29039/62500)), ((179387/1000000),(452357/1000000)), ((423443/500000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(76437/500000)⟩, ⟨14,6,false,(179347/500000)⟩, ⟨15,8,false,(781003/1000000)⟩, ⟨16,3,false,(216529/250000)⟩, ⟨16,5,true,(633359/1000000)⟩, ⟨17,4,false,(436989/500000)⟩, ⟨18,0,true,(129189/1000000)⟩, ⟨19,2,false,(436901/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((129221/1000000),(396867/1000000)), ((164929/1000000),(450663/1000000)), ((633359/1000000),(436901/500000)), ((633359/1000000),(34643/40000)), ((633359/1000000),(436901/500000)), ((633359/1000000),(34643/40000)), ((76437/500000),(179347/500000)), ((387413/1000000),(608537/1000000)), ((120247/250000),(781003/1000000)), ((61073/125000),(335593/500000)), ((164883/200000),1), ((129183/1000000),(29039/62500)), ((179387/1000000),(452357/1000000)), ((423443/500000),1)]
def cutGroup3 : List Cut := [⟨20,4,false,(436901/500000)⟩, ⟨21,3,false,(34643/40000)⟩, ⟨22,5,false,(34643/40000)⟩, ⟨23,4,true,(633359/1000000)⟩, ⟨24,2,true,(633359/1000000)⟩, ⟨25,0,true,(129221/1000000)⟩, ⟨0,1,true,(164929/1000000)⟩, ⟨1,10,true,(164883/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((129221/1000000),(396867/1000000)), ((164929/1000000),(56241/125000)), ((633359/1000000),(873449/1000000)), ((633359/1000000),(34643/40000)), ((633359/1000000),(436901/500000)), ((633359/1000000),(432973/500000)), ((76437/500000),(179347/500000)), ((387413/1000000),(608537/1000000)), ((120247/250000),(781003/1000000)), ((61073/125000),(335593/500000)), ((164883/200000),1), ((65597/500000),(231699/500000)), ((45013/250000),(452033/1000000)), ((13236/15625),1)]
def cutGroup4 : List Cut := [⟨1,13,true,(13236/15625)⟩, ⟨2,12,false,(452033/1000000)⟩, ⟨3,11,true,(65597/500000)⟩, ⟨4,1,false,(56241/125000)⟩, ⟨5,12,true,(45013/250000)⟩, ⟨6,2,false,(873449/1000000)⟩, ⟨7,5,false,(432973/500000)⟩, ⟨8,11,false,(231699/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((129221/1000000),(49471/125000)), ((164929/1000000),(56241/125000)), ((633359/1000000),(873449/1000000)), ((633687/1000000),(34643/40000)), ((633359/1000000),(436901/500000)), ((633359/1000000),(432973/500000)), ((76731/500000),(5597/15625)), ((387997/1000000),(607911/1000000)), ((121699/250000),(781003/1000000)), ((61073/125000),(2094/3125)), ((164883/200000),1), ((65597/500000),(231699/500000)), ((45013/250000),(452033/1000000)), ((13236/15625),1)]
def cutGroup5 : List Cut := [⟨9,7,false,(607911/1000000)⟩, ⟨10,0,false,(49471/125000)⟩, ⟨10,7,true,(387997/1000000)⟩, ⟨11,3,true,(633687/1000000)⟩, ⟨11,9,false,(2094/3125)⟩, ⟨12,8,true,(121699/250000)⟩, ⟨13,6,true,(76731/500000)⟩, ⟨14,6,false,(5597/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((131259/1000000),(49471/125000)), ((164929/1000000),(56241/125000)), ((633359/1000000),(109177/125000)), ((633687/1000000),(432973/500000)), ((633359/1000000),(109177/125000)), ((633687/1000000),(432973/500000)), ((76731/500000),(5597/15625)), ((387997/1000000),(607911/1000000)), ((121699/250000),(390343/500000)), ((61073/125000),(2094/3125)), ((164883/200000),1), ((131259/1000000),(231699/500000)), ((45013/250000),(452033/1000000)), ((13236/15625),1)]
def cutGroup6 : List Cut := [⟨15,8,false,(390343/500000)⟩, ⟨16,3,false,(432973/500000)⟩, ⟨16,5,true,(633687/1000000)⟩, ⟨17,4,false,(873449/1000000)⟩, ⟨18,0,true,(131259/1000000)⟩, ⟨26,11,true,(131259/1000000)⟩, ⟨19,2,false,(109177/125000)⟩, ⟨20,4,false,(109177/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((131259/1000000),(49471/125000)), ((5177/31250),(56241/125000)), ((633687/1000000),(109177/125000)), ((633687/1000000),(54117/62500)), ((633687/1000000),(109177/125000)), ((633687/1000000),(54117/62500)), ((76731/500000),(5597/15625)), ((387997/1000000),(607911/1000000)), ((121699/250000),(390343/500000)), ((61073/125000),(2094/3125)), ((826369/1000000),1), ((131259/1000000),(231699/500000)), ((45013/250000),(225329/500000)), ((21229/25000),1)]
def cutGroup7 : List Cut := [⟨21,3,false,(54117/62500)⟩, ⟨22,5,false,(54117/62500)⟩, ⟨23,4,true,(633687/1000000)⟩, ⟨24,2,true,(633687/1000000)⟩, ⟨0,1,true,(5177/31250)⟩, ⟨1,10,true,(826369/1000000)⟩, ⟨1,13,true,(21229/25000)⟩, ⟨2,12,false,(225329/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((131259/1000000),(197137/500000)), ((5177/31250),(449443/1000000)), ((633687/1000000),(873379/1000000)), ((633687/1000000),(54117/62500)), ((633687/1000000),(109177/125000)), ((633687/1000000),(865791/1000000)), ((76731/500000),(5597/15625)), ((387997/1000000),(30359/50000)), ((121699/250000),(390343/500000)), ((61073/125000),(2094/3125)), ((826369/1000000),1), ((131401/1000000),(92583/200000)), ((22559/125000),(225329/500000)), ((21229/25000),1)]
def cutGroup8 : List Cut := [⟨3,11,true,(131401/1000000)⟩, ⟨4,1,false,(449443/1000000)⟩, ⟨5,12,true,(22559/125000)⟩, ⟨6,2,false,(873379/1000000)⟩, ⟨7,5,false,(865791/1000000)⟩, ⟨8,11,false,(92583/200000)⟩, ⟨9,7,false,(30359/50000)⟩, ⟨10,0,false,(197137/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((131259/1000000),(197137/500000)), ((5177/31250),(449443/1000000)), ((633687/1000000),(873379/1000000)), ((158551/250000),(865791/1000000)), ((633687/1000000),(109177/125000)), ((633687/1000000),(865791/1000000)), ((153689/1000000),(357181/1000000)), ((195189/500000),(30359/50000)), ((121833/250000),(195101/250000)), ((61073/125000),(167361/250000)), ((826369/1000000),1), ((131401/1000000),(92583/200000)), ((22559/125000),(225329/500000)), ((21229/25000),1)]
def cutGroup9 : List Cut := [⟨10,7,true,(195189/500000)⟩, ⟨11,3,true,(158551/250000)⟩, ⟨11,9,false,(167361/250000)⟩, ⟨12,8,true,(121833/250000)⟩, ⟨13,6,true,(153689/1000000)⟩, ⟨14,6,false,(357181/1000000)⟩, ⟨15,8,false,(195101/250000)⟩, ⟨16,3,false,(865791/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((8213/62500),(197137/500000)), ((5177/31250),(449443/1000000)), ((633687/1000000),(174673/200000)), ((158551/250000),(865781/1000000)), ((158551/250000),(174673/200000)), ((158551/250000),(865781/1000000)), ((153689/1000000),(357181/1000000)), ((195189/500000),(30359/50000)), ((121833/250000),(195101/250000)), ((61073/125000),(167361/250000)), ((826369/1000000),1), ((131401/1000000),(92583/200000)), ((22559/125000),(225329/500000)), ((21229/25000),1)]
def cutGroup10 : List Cut := [⟨16,5,true,(158551/250000)⟩, ⟨17,4,false,(873379/1000000)⟩, ⟨18,0,true,(8213/62500)⟩, ⟨19,2,false,(174673/200000)⟩, ⟨20,4,false,(174673/200000)⟩, ⟨21,3,false,(865781/1000000)⟩, ⟨22,5,false,(865781/1000000)⟩, ⟨23,4,true,(158551/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,2,true,(158551/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) :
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  exact coordinate_bounds p hbox hs hstate64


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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15747132263/62500000000))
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
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((11652283649/250000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-24418235573/250000000000))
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
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-159894639231/1000000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((215232297/25000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-60905003517/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-15926693709/100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-30953201469/1000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-1568022439/50000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-277023/1000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((1006503627/25000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-127993855411/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-1145206941/62500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-44854230651/200000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3173394003/50000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-29459680929/1000000000000))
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

def seeds : List Endpoint := [⟨189, false, (296194097187/500000000000)⟩, ⟨158, false, (160985308419/200000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨138, false, (76285221417/125000000000)⟩, ⟨359, false, (692893/1000000)⟩, ⟨135, false, (174673/200000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨128, false, (3121252371/3906250000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨239, false, (707701/1000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨89, false, (434297577303/500000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨48, false, (36719/50000)⟩, ⟨39, false, (51113619909/62500000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨35, false, (174673/200000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨349, true, (93903961707/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (15924390279/50000000000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5785174277/12500000000)⟩, ⟨249, true, (230871183723/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (428250891393/1000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (44955742259/125000000000)⟩, ⟨38, true, (96231733461/1000000000000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (296194097187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((296194097187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (160985308419/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((160985308419/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (377197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((377197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (76285221417/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((76285221417/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (692893/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((692893/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174673/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174673/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (189657136173/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((189657136173/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (865781/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((865781/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (104048776749/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((104048776749/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (90098984783/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((90098984783/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (3121252371/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((3121252371/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (38638468773/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((38638468773/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (408233306541/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((408233306541/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (25779522099/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((25779522099/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (865781/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((865781/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6714825723/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6714825723/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (707701/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((707701/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (612714079481/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((612714079481/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (434297577303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((434297577303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (37615082291/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((37615082291/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (173719622711/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((173719622711/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (128275135029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((128275135029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (24307856259/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((24307856259/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (36719/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((36719/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51113619909/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51113619909/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (128275135029/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((128275135029/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174673/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174673/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (161214342211/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((161214342211/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (44992204291/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((44992204291/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (606189520601/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((606189520601/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (134219/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-134219/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (158551/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-158551/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (93903961707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-93903961707/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (15924390279/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-15924390279/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (158551/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-158551/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5785174277/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5785174277/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (230871183723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-230871183723/500000000000))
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
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (428250891393/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-428250891393/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (44955742259/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-44955742259/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (96231733461/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-96231733461/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (15747132263/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15747132263/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (158551/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-158551/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,2,3,5,9⟩
def clause : Clause := [[(-1,[23, 59]), (1,[25, 39]), (-1,[29, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(1,[24, 147]), (-1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,3,5,9⟩
def clause : Clause := [[(-1,[123, 159]), (1,[125, 139]), (-1,[129, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(1,[27, 147]), (-1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,7,9⟩
def clause : Clause := [[(-1,[18, 789]), (1,[78, 189]), (-1,[89, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,4,5⟩
def clause : Clause := [[(-1,[29, 459]), (1,[49, 259]), (-1,[59, 249])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(-1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (1,[179, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 0 3 7 9
def clause : Clause := [[(-1,[37, 269]), (-1,[379, 26]), (-1,[79, 236]), (1,[39, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (1,[569, 13]), (-1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 6 0 3 8 9
def clause : Clause := [[(-1,[38, 169]), (-1,[389, 16]), (-1,[89, 136]), (1,[39, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 9 2 4 5 1
def clause : Clause := [[(-1,[245, 169]), (-1,[145, 269]), (1,[125, 469]), (-1,[124, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (2,3,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (9,5,3,2,0) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (395641/250000)
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,0,8)]), (1,[(0,6,7)]), (1,[(8,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,2,1,8,9⟩
def clause : Clause := [[(-1,[123, 389]), (-1,[238, 139]), (1,[239, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(-1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (1,[179, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(1,[58, 479]), (-1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 1 7 0 3 8 9
def clause : Clause := [[(-1,[38, 179]), (-1,[389, 17]), (1,[89, 137]), (-1,[39, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (-1,[135, 269]), (1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 7 8 0 4 5 9
def clause : Clause := [[(-1,[45, 789]), (-1,[459, 78]), (-1,[59, 478]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨8,2,3,1,9⟩
def clause : Clause := [[(-1,[238, 189]), (-1,[128, 389]), (1,[289, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(-1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 9 2 3 1 8
def clause : Clause := [[(-1,[123, 689]), (-1,[138, 269]), (1,[128, 369]), (-1,[238, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 9 5 3 2 0 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (171/500) (153/250) (38/125) (395641/250000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (171/500) (29294041311/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,3,4) true (29294041311/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-29294041311/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,9) true (153/250) (93903961707/250000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (93903961707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-93903961707/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 6) (j := 0) (k := 3) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 0) (c := 8) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 8)| ≤ sarea (W 9) (W 0) (W 8) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 8) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [81, 70, 79, 78, 24], ⟨25, true, (124043/500000)⟩⟩, ⟨.polynomial 1, [82, 65, 80, 77, 25], ⟨28, true, (111749/1000000)⟩⟩, ⟨.polynomial 2, [80, 68, 77, 74, 21], ⟨36, true, (6143/40000)⟩⟩, ⟨.polynomial 3, [75, 67, 74, 69, 22], ⟨68, true, (21677/125000)⟩⟩, ⟨.polynomial 4, [67, 53, 66, 55, 7], ⟨234, true, (139161/1000000)⟩⟩, ⟨.polynomial 5, [79, 64, 78, 65, 34], ⟨147, true, (5971/40000)⟩⟩, ⟨.polynomial 6, [66, 51, 61, 57, 23], ⟨146, true, (201599/1000000)⟩⟩, ⟨.polynomial 7, [64, 52, 62, 54, 24], ⟨156, true, (166509/1000000)⟩⟩]
def state0 : List Endpoint := [⟨156, true, (166509/1000000)⟩, ⟨146, true, (201599/1000000)⟩, ⟨147, true, (5971/40000)⟩, ⟨234, true, (139161/1000000)⟩, ⟨68, true, (21677/125000)⟩, ⟨36, true, (6143/40000)⟩, ⟨28, true, (111749/1000000)⟩, ⟨25, true, (124043/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 44, 61, 55, 20], ⟨139, true, (248497/1000000)⟩⟩, ⟨.polynomial 9, [69, 45, 62, 50, 21], ⟨149, true, (24983/200000)⟩⟩, ⟨.polynomial 10, [83, 64, 78, 69, 12], ⟨27, true, (137577/1000000)⟩⟩, ⟨.polynomial 11, [9, 53, 75, 73, 19], ⟨38, true, (57497/500000)⟩⟩, ⟨.polynomial 12, [79, 42, 76, 44, 12], ⟨78, true, (9547/62500)⟩⟩, ⟨.polynomial 13, [92, 51, 83, 71, 35], ⟨259, true, (7959/40000)⟩⟩, ⟨.polynomial 14, [77, 86, 59, 13, 69, 92, 35], ⟨236, true, (42097/250000)⟩⟩, ⟨.polynomial 15, [76, 84, 56, 95, 75, 87, 27], ⟨46, true, (63059/500000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (63059/500000)⟩, ⟨236, true, (42097/250000)⟩, ⟨259, true, (7959/40000)⟩, ⟨78, true, (9547/62500)⟩, ⟨38, true, (57497/500000)⟩, ⟨27, true, (137577/1000000)⟩, ⟨149, true, (24983/200000)⟩, ⟨139, true, (248497/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 84, 57, 5, 73, 89, 30], ⟨57, true, (3219/20000)⟩⟩, ⟨.polynomial 17, [49, 3, 47, 74, 48, 73, 28], ⟨179, true, (5661/50000)⟩⟩, ⟨.polynomial 18, [95, 70, 61, 98, 83, 3, 42], ⟨267, true, (96673/1000000)⟩⟩, ⟨.polynomial 19, [91, 10, 85, 66, 89, 64, 44], ⟨569, true, (168447/1000000)⟩⟩, ⟨.polynomial 20, [10, 5, 73, 70, 78, 65, 34], ⟨369, true, (176527/1000000)⟩⟩, ⟨.polynomial 21, [9, 54, 63, 90, 85, 66, 45], ⟨168, true, (123723/1000000)⟩⟩, ⟨.polynomial 22, [83, 55, 63, 74, 82, 2, 34], ⟨469, true, (23781/125000)⟩⟩, ⟨.polynomial 23, [18, 55, 83, 67, 86, 60, 30], ⟨278, true, (23893/200000)⟩⟩]
def state2 : List Endpoint := [⟨278, true, (23893/200000)⟩, ⟨469, true, (23781/125000)⟩, ⟨168, true, (123723/1000000)⟩, ⟨369, true, (176527/1000000)⟩, ⟨569, true, (168447/1000000)⟩, ⟨267, true, (96673/1000000)⟩, ⟨179, true, (5661/50000)⟩, ⟨57, true, (3219/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 97, 83], ⟨24, true, (323577/1000000)⟩⟩, ⟨.polynomial 25, [22, 91, 4], ⟨39, true, (211551/500000)⟩⟩, ⟨.polynomial 26, [10, 95, 19], ⟨14, true, (420717/1000000)⟩⟩, ⟨.polynomial 27, [11, 93, 4], ⟨49, true, (204683/500000)⟩⟩, ⟨.polynomial 28, [101, 15, 65], ⟨48, true, (5293/15625)⟩⟩, ⟨.polynomial 29, [101, 98, 21], ⟨15, true, (352509/1000000)⟩⟩, ⟨.polynomial 30, [102, 96, 10], ⟨59, true, (354447/1000000)⟩⟩, ⟨.polynomial 31, [100, 27, 9], ⟨18, true, (390139/1000000)⟩⟩]
def state3 : List Endpoint := [⟨18, true, (390139/1000000)⟩, ⟨59, true, (354447/1000000)⟩, ⟨15, true, (352509/1000000)⟩, ⟨48, true, (5293/15625)⟩, ⟨49, true, (204683/500000)⟩, ⟨14, true, (420717/1000000)⟩, ⟨39, true, (211551/500000)⟩, ⟨24, true, (323577/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 87, 77], ⟨123, true, (88597/250000)⟩⟩, ⟨.polynomial 33, [88, 14, 67], ⟨127, true, (282673/1000000)⟩⟩, ⟨.polynomial 34, [28, 71, 66], ⟨148, true, (13411/40000)⟩⟩, ⟨.polynomial 35, [67, 17, 65], ⟨189, true, (14961/50000)⟩⟩, ⟨.polynomial 36, [3, 45], ⟨239, true, (198327/1000000)⟩⟩, ⟨.polynomial 37, [3, 46], ⟨279, true, (158193/1000000)⟩⟩, ⟨.polynomial 38, [3, 38], ⟨489, true, (141127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [68, 98, 112, 28, 27, 101, 88], ⟨378, true, (48187/500000)⟩⟩]
def state4 : List Endpoint := [⟨378, true, (48187/500000)⟩, ⟨489, true, (141127/1000000)⟩, ⟨279, true, (158193/1000000)⟩, ⟨239, true, (198327/1000000)⟩, ⟨189, true, (14961/50000)⟩, ⟨148, true, (13411/40000)⟩, ⟨127, true, (282673/1000000)⟩, ⟨123, true, (88597/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [69, 99, 113, 29, 13, 100], ⟨147, true, (21377/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,9, false⟩, [70, 100, 114, 30, 13, 99], ⟨479, true, (133643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [71, 101, 115, 31, 11, 28, 80], ⟨579, true, (18671/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 89, 26, 120, 14, 92, 82], ⟨478, true, (1862/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 89, 113, 41, 31, 4, 76], ⟨678, true, (102153/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [66, 37, 114, 117, 118, 85, 4], ⟨467, true, (13039/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [65, 26, 112, 118, 124, 20], ⟨36, true, (163381/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [66, 27, 113, 119, 73, 51], ⟨356, false, (710521/1000000)⟩⟩]
def state5 : List Endpoint := [⟨356, false, (710521/1000000)⟩, ⟨36, true, (163381/1000000)⟩, ⟨467, true, (13039/125000)⟩, ⟨678, true, (102153/1000000)⟩, ⟨478, true, (1862/15625)⟩, ⟨579, true, (18671/125000)⟩, ⟨479, true, (133643/1000000)⟩, ⟨147, true, (21377/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨356, false, (710521/1000000)⟩, ⟨36, true, (163381/1000000)⟩, ⟨467, true, (13039/125000)⟩, ⟨678, true, (102153/1000000)⟩, ⟨478, true, (1862/15625)⟩, ⟨579, true, (18671/125000)⟩, ⟨479, true, (133643/1000000)⟩, ⟨147, true, (21377/125000)⟩, ⟨489, true, (141127/1000000)⟩, ⟨279, true, (158193/1000000)⟩, ⟨239, true, (198327/1000000)⟩, ⟨189, true, (14961/50000)⟩, ⟨127, true, (282673/1000000)⟩, ⟨123, true, (88597/250000)⟩, ⟨18, true, (390139/1000000)⟩, ⟨59, true, (354447/1000000)⟩, ⟨15, true, (352509/1000000)⟩, ⟨14, true, (420717/1000000)⟩, ⟨24, true, (323577/1000000)⟩, ⟨278, true, (23893/200000)⟩, ⟨369, true, (176527/1000000)⟩, ⟨46, true, (63059/500000)⟩, ⟨236, true, (42097/250000)⟩, ⟨38, true, (57497/500000)⟩, ⟨149, true, (24983/200000)⟩, ⟨139, true, (248497/1000000)⟩, ⟨156, true, (166509/1000000)⟩, ⟨146, true, (201599/1000000)⟩, ⟨234, true, (139161/1000000)⟩, ⟨68, true, (21677/125000)⟩, ⟨189, false, (296194097187/500000000000)⟩, ⟨158, false, (160985308419/200000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨138, false, (76285221417/125000000000)⟩, ⟨135, false, (174673/200000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨128, false, (3121252371/3906250000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨239, false, (707701/1000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨89, false, (434297577303/500000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨48, false, (36719/50000)⟩, ⟨39, false, (51113619909/62500000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨349, true, (93903961707/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5785174277/12500000000)⟩, ⟨249, true, (230871183723/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 23, 24, 27, 32, 33, 36, 38, 39, 40, 41, 43, 44, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 83, 84, 86, 87, 89, 90, 91, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 117, 120, 121, 125, 126, 127, 128, 129] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [46, 68, 76, 22, 79, 71, 24], ⟨469, true, (53523/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [44, 8, 13, 81, 29, 74], ⟨347, true, (23903/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [44, 8, 11, 82, 85, 74, 68], ⟨378, true, (7123/62500)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [43, 64, 22, 80, 95, 90, 32], ⟨67, true, (102677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [44, 65, 23, 81, 79, 66, 15], ⟨179, true, (70101/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [42, 63, 14, 24, 87, 69, 68], ⟨457, true, (113781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,2, false⟩, [41, 12, 73, 4, 99, 24, 97], ⟨27, true, (36177/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [42, 13, 74, 5, 20, 88, 82], ⟨127, true, (68631/200000)⟩⟩]
def state6 : List Endpoint := [⟨127, true, (68631/200000)⟩, ⟨27, true, (36177/250000)⟩, ⟨457, true, (113781/1000000)⟩, ⟨179, true, (70101/500000)⟩, ⟨67, true, (102677/1000000)⟩, ⟨378, true, (7123/62500)⟩, ⟨347, true, (23903/250000)⟩, ⟨469, true, (53523/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 14, 75, 6, 76, 35, 68], ⟨167, true, (106313/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [39, 67, 4, 68, 22, 92, 19], ⟨237, true, (150571/1000000)⟩⟩, ⟨.polynomial 39, [25, 66], ⟨259, true, (134113/500000)⟩⟩, ⟨.polynomial 40, [95, 67], ⟨289, true, (452041/1000000)⟩⟩, ⟨.polynomial 41, [25, 50], ⟨239, true, (253507/1000000)⟩⟩, ⟨.polynomial 42, [9, 16], ⟨89, true, (2224/3125)⟩⟩, ⟨.polynomial 43, [16, 5], ⟨124, true, (28699/40000)⟩⟩, ⟨.polynomial 44, [8, 103, 95], ⟨24, true, (82677/250000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (82677/250000)⟩, ⟨124, true, (28699/40000)⟩, ⟨89, true, (2224/3125)⟩, ⟨239, true, (253507/1000000)⟩, ⟨289, true, (452041/1000000)⟩, ⟨259, true, (134113/500000)⟩, ⟨237, true, (150571/1000000)⟩, ⟨167, true, (106313/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [17, 101, 36], ⟨39, true, (108227/250000)⟩⟩, ⟨.polynomial 46, [38, 102, 16], ⟨49, true, (43321/100000)⟩⟩, ⟨.polynomial 47, [104, 14, 9], ⟨17, true, (30199/100000)⟩⟩, ⟨.polynomial 48, [9, 96, 88], ⟨235, true, (336571/1000000)⟩⟩, ⟨.polynomial 49, [100, 97, 14], ⟨245, true, (299781/1000000)⟩⟩, ⟨.polynomial 50, [90, 88, 26], ⟨359, true, (41921/125000)⟩⟩, ⟨.polynomial 51, [19, 89, 80], ⟨389, true, (4687/15625)⟩⟩, ⟨.polynomial 52, [82, 18, 81], ⟨189, true, (163101/500000)⟩⟩]
def state8 : List Endpoint := [⟨189, true, (163101/500000)⟩, ⟨389, true, (4687/15625)⟩, ⟨359, true, (41921/125000)⟩, ⟨245, true, (299781/1000000)⟩, ⟨235, true, (336571/1000000)⟩, ⟨17, true, (30199/100000)⟩, ⟨49, true, (43321/100000)⟩, ⟨39, true, (108227/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [117, 39, 115, 114, 77], ⟨25, true, (128333/500000)⟩⟩, ⟨.polynomial 1, [118, 11, 116, 48, 78], ⟨28, true, (751/6250)⟩⟩, ⟨.polynomial 2, [116, 111, 9, 113, 74], ⟨36, true, (5153/31250)⟩⟩, ⟨.polynomial 4, [40, 99, 110, 100, 60], ⟨234, true, (3013/20000)⟩⟩, ⟨.polynomial 53, [41, 5, 111, 53, 73], ⟨138, true, (182867/1000000)⟩⟩, ⟨.polynomial 54, [13, 94, 46, 8, 72], ⟨45, true, (196943/1000000)⟩⟩, ⟨.polynomial 5, [47, 110, 118, 15, 87], ⟨147, true, (87309/500000)⟩⟩, ⟨.polynomial 55, [3, 0, 111, 104, 74], ⟨347, true, (24627/250000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (24627/250000)⟩, ⟨147, true, (87309/500000)⟩, ⟨45, true, (196943/1000000)⟩, ⟨138, true, (182867/1000000)⟩, ⟨234, true, (3013/20000)⟩, ⟨36, true, (5153/31250)⟩, ⟨28, true, (751/6250)⟩, ⟨25, true, (128333/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨347, true, (24627/250000)⟩, ⟨147, true, (87309/500000)⟩, ⟨45, true, (196943/1000000)⟩, ⟨138, true, (182867/1000000)⟩, ⟨234, true, (3013/20000)⟩, ⟨36, true, (5153/31250)⟩, ⟨28, true, (751/6250)⟩, ⟨25, true, (128333/500000)⟩, ⟨189, true, (163101/500000)⟩, ⟨389, true, (4687/15625)⟩, ⟨359, true, (41921/125000)⟩, ⟨245, true, (299781/1000000)⟩, ⟨235, true, (336571/1000000)⟩, ⟨17, true, (30199/100000)⟩, ⟨49, true, (43321/100000)⟩, ⟨39, true, (108227/250000)⟩, ⟨124, true, (28699/40000)⟩, ⟨89, true, (2224/3125)⟩, ⟨239, true, (253507/1000000)⟩, ⟨289, true, (452041/1000000)⟩, ⟨259, true, (134113/500000)⟩, ⟨127, true, (68631/200000)⟩, ⟨457, true, (113781/1000000)⟩, ⟨378, true, (7123/62500)⟩, ⟨356, false, (710521/1000000)⟩, ⟨478, true, (1862/15625)⟩, ⟨489, true, (141127/1000000)⟩, ⟨123, true, (88597/250000)⟩, ⟨18, true, (390139/1000000)⟩, ⟨59, true, (354447/1000000)⟩, ⟨15, true, (352509/1000000)⟩, ⟨14, true, (420717/1000000)⟩, ⟨156, true, (166509/1000000)⟩, ⟨189, false, (296194097187/500000000000)⟩, ⟨158, false, (160985308419/200000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨135, false, (174673/200000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨128, false, (3121252371/3906250000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨89, false, (434297577303/500000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨48, false, (36719/50000)⟩, ⟨39, false, (51113619909/62500000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨349, true, (93903961707/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5785174277/12500000000)⟩, ⟨249, true, (230871183723/500000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 26, 29, 32, 36, 40, 45, 46, 47, 48, 49, 58, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [16, 67, 75, 72, 47], ⟨146, true, (102581/500000)⟩⟩, ⟨.polynomial 8, [28, 63, 75, 70, 44], ⟨139, true, (64271/250000)⟩⟩, ⟨.polynomial 9, [18, 64, 76, 67, 45], ⟨149, true, (127589/1000000)⟩⟩, ⟨.polynomial 10, [87, 24, 16, 82, 38], ⟨27, true, (19883/125000)⟩⟩, ⟨.polynomial 11, [10, 13, 21, 84, 43], ⟨38, true, (24563/200000)⟩⟩, ⟨.polynomial 12, [33, 64, 22, 65, 38], ⟨78, true, (10811/62500)⟩⟩, ⟨.polynomial 56, [35, 32, 23, 69, 58], ⟨589, true, (37349/250000)⟩⟩, ⟨.polynomial 57, [67, 21, 66, 38, 15, 91, 60], ⟨179, true, (18681/125000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (18681/125000)⟩, ⟨589, true, (37349/250000)⟩, ⟨78, true, (10811/62500)⟩, ⟨38, true, (24563/200000)⟩, ⟨27, true, (19883/125000)⟩, ⟨149, true, (127589/1000000)⟩, ⟨139, true, (64271/250000)⟩, ⟨146, true, (102581/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 14, [35, 91, 75, 15, 83, 94, 59], ⟨236, true, (180563/1000000)⟩⟩, ⟨.polynomial 15, [20, 91, 74, 97, 25, 92, 52], ⟨46, true, (131159/1000000)⟩⟩, ⟨.polynomial 16, [21, 23, 75, 6, 87, 94, 55], ⟨57, true, (89469/500000)⟩⟩, ⟨.polynomial 19, [94, 9, 92, 80, 40, 78, 66], ⟨569, true, (22579/125000)⟩⟩, ⟨.polynomial 58, [5, 96, 29, 34, 41, 37, 62], ⟨479, true, (3157/20000)⟩⟩, ⟨.polynomial 21, [8, 74, 22, 95, 30, 80, 67], ⟨168, true, (8063/62500)⟩⟩, ⟨.polynomial 59, [9, 6, 23, 27, 29, 74, 62], ⟨137, true, (85887/500000)⟩⟩, ⟨.polynomial 60, [27, 76, 84, 88, 42, 3, 58], ⟨369, true, (9449/50000)⟩⟩]
def state11 : List Endpoint := [⟨369, true, (9449/50000)⟩, ⟨137, true, (85887/500000)⟩, ⟨168, true, (8063/62500)⟩, ⟨479, true, (3157/20000)⟩, ⟨569, true, (22579/125000)⟩, ⟨57, true, (89469/500000)⟩, ⟨46, true, (131159/1000000)⟩, ⟨236, true, (180563/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [18, 75, 79, 10, 45, 41, 68], ⟨578, true, (98529/1000000)⟩⟩, ⟨.polynomial 23, [21, 77, 33, 40, 44, 42, 55], ⟨278, true, (79703/500000)⟩⟩, ⟨.polynomial 24, [14, 102, 97], ⟨24, true, (43133/125000)⟩⟩, ⟨.polynomial 25, [24, 100, 3], ⟨39, true, (111719/250000)⟩⟩, ⟨.polynomial 26, [10, 102, 19], ⟨14, true, (429321/1000000)⟩⟩, ⟨.polynomial 30, [104, 102, 9], ⟨59, true, (45829/125000)⟩⟩, ⟨.polynomial 62, [11, 16, 5], ⟨58, true, (450443/1000000)⟩⟩, ⟨.polynomial 32, [14, 98, 90], ⟨123, true, (366563/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (366563/1000000)⟩, ⟨58, true, (450443/1000000)⟩, ⟨59, true, (45829/125000)⟩, ⟨14, true, (429321/1000000)⟩, ⟨39, true, (111719/250000)⟩, ⟨24, true, (43133/125000)⟩, ⟨278, true, (79703/500000)⟩, ⟨578, true, (98529/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [100, 6, 7], ⟨258, true, (70187/200000)⟩⟩, ⟨.polynomial 34, [26, 50, 85], ⟨148, true, (193393/500000)⟩⟩, ⟨.polynomial 35, [86, 18, 85], ⟨189, true, (41931/125000)⟩⟩, ⟨.polynomial 64, [39, 73], ⟨234, true, (79917/500000)⟩⟩, ⟨.polynomial 37, [49, 68], ⟨279, true, (192041/1000000)⟩⟩, ⟨.polynomial 38, [3, 62], ⟨489, true, (162809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [88, 109, 114, 26, 9, 46], ⟨147, true, (87969/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [89, 110, 115, 27, 9, 51, 94], ⟨579, true, (80931/500000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (80931/500000)⟩, ⟨147, true, (87969/500000)⟩, ⟨489, true, (162809/1000000)⟩, ⟨279, true, (192041/1000000)⟩, ⟨234, true, (79917/500000)⟩, ⟨189, true, (41931/125000)⟩, ⟨148, true, (193393/500000)⟩, ⟨258, true, (70187/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [89, 105, 113, 120, 118, 44, 42], ⟨356, true, (198693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [89, 33, 117, 118, 63, 102, 98], ⟨157, true, (218581/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [89, 101, 116, 39, 28, 57, 94], ⟨678, true, (26909/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [90, 102, 117, 40, 52, 44, 8], ⟨689, true, (92197/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [87, 68, 118, 119, 17, 47, 52], ⟨246, true, (186051/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [88, 69, 119, 120, 121, 59, 6], ⟨467, true, (108039/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [87, 26, 119, 121, 124, 18], ⟨36, true, (83527/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [88, 27, 120, 122, 16, 56], ⟨68, true, (179577/1000000)⟩⟩]
def state14 : List Endpoint := [⟨68, true, (179577/1000000)⟩, ⟨36, true, (83527/500000)⟩, ⟨467, true, (108039/1000000)⟩, ⟨246, true, (186051/500000)⟩, ⟨689, true, (92197/250000)⟩, ⟨678, true, (26909/250000)⟩, ⟨157, true, (218581/1000000)⟩, ⟨356, true, (198693/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 2,8, false⟩, [89, 28, 121, 123, 46, 15, 59], ⟨268, true, (3236/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [88, 108, 116, 32, 119, 111, 38], ⟨469, true, (107977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [87, 11, 63, 121, 14, 114], ⟨347, true, (25151/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 30, 14, 122, 123, 114, 52], ⟨378, true, (29083/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [86, 27, 26, 120, 132, 127, 4], ⟨67, true, (103419/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [85, 106, 118, 120, 125, 48, 54], ⟨368, true, (77139/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [85, 105, 17, 28, 57, 110, 109], ⟨457, true, (58051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [84, 34, 113, 4, 23, 63, 121], ⟨127, true, (350971/1000000)⟩⟩]
def state15 : List Endpoint := [⟨127, true, (350971/1000000)⟩, ⟨457, true, (58051/500000)⟩, ⟨368, true, (77139/500000)⟩, ⟨67, true, (103419/1000000)⟩, ⟨378, true, (29083/250000)⟩, ⟨347, true, (25151/250000)⟩, ⟨469, true, (107977/500000)⟩, ⟨268, true, (3236/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨127, true, (350971/1000000)⟩, ⟨457, true, (58051/500000)⟩, ⟨368, true, (77139/500000)⟩, ⟨67, true, (103419/1000000)⟩, ⟨378, true, (29083/250000)⟩, ⟨347, true, (25151/250000)⟩, ⟨469, true, (107977/500000)⟩, ⟨268, true, (3236/15625)⟩, ⟨68, true, (179577/1000000)⟩, ⟨36, true, (83527/500000)⟩, ⟨467, true, (108039/1000000)⟩, ⟨246, true, (186051/500000)⟩, ⟨689, true, (92197/250000)⟩, ⟨678, true, (26909/250000)⟩, ⟨157, true, (218581/1000000)⟩, ⟨356, true, (198693/500000)⟩, ⟨579, true, (80931/500000)⟩, ⟨489, true, (162809/1000000)⟩, ⟨234, true, (79917/500000)⟩, ⟨189, true, (41931/125000)⟩, ⟨148, true, (193393/500000)⟩, ⟨123, true, (366563/1000000)⟩, ⟨59, true, (45829/125000)⟩, ⟨14, true, (429321/1000000)⟩, ⟨24, true, (43133/125000)⟩, ⟨578, true, (98529/1000000)⟩, ⟨369, true, (9449/50000)⟩, ⟨137, true, (85887/500000)⟩, ⟨168, true, (8063/62500)⟩, ⟨479, true, (3157/20000)⟩, ⟨46, true, (131159/1000000)⟩, ⟨179, true, (18681/125000)⟩, ⟨38, true, (24563/200000)⟩, ⟨146, true, (102581/500000)⟩, ⟨239, true, (253507/1000000)⟩, ⟨356, false, (710521/1000000)⟩, ⟨15, true, (352509/1000000)⟩, ⟨156, true, (166509/1000000)⟩, ⟨189, false, (296194097187/500000000000)⟩, ⟨158, false, (160985308419/200000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨135, false, (174673/200000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨128, false, (3121252371/3906250000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨48, false, (36719/50000)⟩, ⟨39, false, (51113619909/62500000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5785174277/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 29, 31, 32, 33, 34, 35, 38, 40, 43, 47, 66, 72, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 29, 70, 5, 71, 33, 65], ⟨167, true, (106749/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 15, 28, 73, 75, 69, 21], ⟨478, true, (124283/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [41, 66, 27, 16, 17, 73, 4], ⟨367, true, (18101/125000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [41, 66, 34, 67, 24, 85, 37], ⟨237, true, (32229/200000)⟩⟩, ⟨.polynomial 39, [26, 65], ⟨259, true, (277447/1000000)⟩⟩, ⟨.polynomial 41, [26, 50], ⟨239, true, (32777/125000)⟩⟩, ⟨.polynomial 42, [9, 19], ⟨89, true, (143581/200000)⟩⟩, ⟨.polynomial 43, [17, 6], ⟨124, true, (360819/500000)⟩⟩]
def state16 : List Endpoint := [⟨124, true, (360819/500000)⟩, ⟨89, true, (143581/200000)⟩, ⟨239, true, (32777/125000)⟩, ⟨259, true, (277447/1000000)⟩, ⟨237, true, (32229/200000)⟩, ⟨367, true, (18101/125000)⟩, ⟨478, true, (124283/1000000)⟩, ⟨167, true, (106749/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [17, 91, 34], ⟨39, true, (224517/500000)⟩⟩, ⟨.polynomial 46, [39, 92, 15], ⟨49, true, (440113/1000000)⟩⟩, ⟨.polynomial 47, [94, 13, 9], ⟨17, true, (4737/15625)⟩⟩, ⟨.polynomial 65, [95, 19, 39], ⟨18, true, (80317/200000)⟩⟩, ⟨.polynomial 48, [8, 91, 84], ⟨235, true, (69429/200000)⟩⟩, ⟨.polynomial 49, [94, 92, 14], ⟨245, true, (151051/500000)⟩⟩, ⟨.polynomial 66, [92, 21, 42], ⟨128, true, (53639/125000)⟩⟩, ⟨.polynomial 50, [87, 85, 31], ⟨359, true, (173931/500000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (173931/500000)⟩, ⟨128, true, (53639/125000)⟩, ⟨245, true, (151051/500000)⟩, ⟨235, true, (69429/200000)⟩, ⟨18, true, (80317/200000)⟩, ⟨17, true, (4737/15625)⟩, ⟨49, true, (440113/1000000)⟩, ⟨39, true, (224517/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [20, 86, 79], ⟨389, true, (75583/250000)⟩⟩, ⟨.polynomial 67, [27, 15, 30], ⟨468, true, (169979/500000)⟩⟩, ⟨.polynomial 0, [109, 40, 107, 106, 76], ⟨25, true, (64513/250000)⟩⟩, ⟨.polynomial 1, [110, 12, 108, 51, 77], ⟨28, true, (7721/62500)⟩⟩, ⟨.polynomial 2, [108, 103, 11, 105, 73], ⟨36, true, (41847/250000)⟩⟩, ⟨.polynomial 54, [45, 90, 44, 7, 71], ⟨45, true, (203299/1000000)⟩⟩, ⟨.polynomial 5, [45, 103, 108, 14, 84], ⟨147, true, (176577/1000000)⟩⟩, ⟨.polynomial 55, [41, 0, 104, 98, 73], ⟨347, true, (50361/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, true, (50361/500000)⟩, ⟨147, true, (176577/1000000)⟩, ⟨45, true, (203299/1000000)⟩, ⟨36, true, (41847/250000)⟩, ⟨28, true, (7721/62500)⟩, ⟨25, true, (64513/250000)⟩, ⟨468, true, (169979/500000)⟩, ⟨389, true, (75583/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 6, [16, 95, 102, 99, 76], ⟨146, true, (102897/500000)⟩⟩, ⟨.polynomial 8, [46, 91, 102, 98, 73], ⟨139, true, (258471/1000000)⟩⟩, ⟨.polynomial 9, [18, 92, 103, 95, 74], ⟨149, true, (128063/1000000)⟩⟩, ⟨.polynomial 10, [113, 27, 16, 108, 67], ⟨27, true, (161281/1000000)⟩⟩, ⟨.polynomial 11, [8, 11, 21, 110, 72], ⟨38, true, (62539/500000)⟩⟩, ⟨.polynomial 12, [17, 92, 22, 93, 67], ⟨78, true, (703/4000)⟩⟩, ⟨.polynomial 68, [112, 49, 15, 13, 74], ⟨138, true, (38667/200000)⟩⟩, ⟨.polynomial 56, [53, 48, 24, 98, 87], ⟨589, true, (162571/1000000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (162571/1000000)⟩, ⟨138, true, (38667/200000)⟩, ⟨78, true, (703/4000)⟩, ⟨38, true, (62539/500000)⟩, ⟨27, true, (161281/1000000)⟩, ⟨149, true, (128063/1000000)⟩, ⟨139, true, (258471/1000000)⟩, ⟨146, true, (102897/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨589, true, (162571/1000000)⟩, ⟨138, true, (38667/200000)⟩, ⟨78, true, (703/4000)⟩, ⟨38, true, (62539/500000)⟩, ⟨27, true, (161281/1000000)⟩, ⟨149, true, (128063/1000000)⟩, ⟨139, true, (258471/1000000)⟩, ⟨146, true, (102897/500000)⟩, ⟨347, true, (50361/500000)⟩, ⟨147, true, (176577/1000000)⟩, ⟨45, true, (203299/1000000)⟩, ⟨36, true, (41847/250000)⟩, ⟨25, true, (64513/250000)⟩, ⟨468, true, (169979/500000)⟩, ⟨389, true, (75583/250000)⟩, ⟨359, true, (173931/500000)⟩, ⟨245, true, (151051/500000)⟩, ⟨235, true, (69429/200000)⟩, ⟨17, true, (4737/15625)⟩, ⟨49, true, (440113/1000000)⟩, ⟨124, true, (360819/500000)⟩, ⟨89, true, (143581/200000)⟩, ⟨239, true, (32777/125000)⟩, ⟨259, true, (277447/1000000)⟩, ⟨367, true, (18101/125000)⟩, ⟨478, true, (124283/1000000)⟩, ⟨127, true, (350971/1000000)⟩, ⟨457, true, (58051/500000)⟩, ⟨378, true, (29083/250000)⟩, ⟨246, true, (186051/500000)⟩, ⟨689, true, (92197/250000)⟩, ⟨234, true, (79917/500000)⟩, ⟨189, true, (41931/125000)⟩, ⟨123, true, (366563/1000000)⟩, ⟨59, true, (45829/125000)⟩, ⟨14, true, (429321/1000000)⟩, ⟨356, false, (710521/1000000)⟩, ⟨15, true, (352509/1000000)⟩, ⟨156, true, (166509/1000000)⟩, ⟨189, false, (296194097187/500000000000)⟩, ⟨158, false, (160985308419/200000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨128, false, (3121252371/3906250000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨48, false, (36719/50000)⟩, ⟨39, false, (51113619909/62500000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (5785174277/12500000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 32, 33, 36, 43, 44, 50, 51, 53, 54, 55, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [64, 19, 63, 35, 32, 85, 57], ⟨179, true, (152583/1000000)⟩⟩, ⟨.polynomial 14, [34, 85, 71, 13, 78, 88, 56], ⟨236, true, (182529/1000000)⟩⟩, ⟨.polynomial 15, [18, 85, 70, 91, 22, 86, 50], ⟨46, true, (131897/1000000)⟩⟩, ⟨.polynomial 16, [19, 21, 71, 7, 82, 88, 53], ⟨57, true, (180503/1000000)⟩⟩, ⟨.polynomial 69, [14, 79, 70, 93, 38, 33, 60], ⟨256, true, (210811/1000000)⟩⟩, ⟨.polynomial 19, [89, 11, 87, 77, 39, 75, 64], ⟨569, true, (913/5000)⟩⟩, ⟨.polynomial 58, [6, 91, 27, 33, 40, 31, 60], ⟨479, true, (6633/40000)⟩⟩, ⟨.polynomial 21, [10, 72, 21, 90, 28, 77, 65], ⟨168, true, (65121/500000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (65121/500000)⟩, ⟨479, true, (6633/40000)⟩, ⟨569, true, (913/5000)⟩, ⟨256, true, (210811/1000000)⟩, ⟨57, true, (180503/1000000)⟩, ⟨46, true, (131897/1000000)⟩, ⟨236, true, (182529/1000000)⟩, ⟨179, true, (152583/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 70, [41, 38, 9, 83, 89, 73, 54], ⟨369, true, (202509/1000000)⟩⟩, ⟨.polynomial 61, [19, 72, 75, 11, 43, 34, 65], ⟨578, true, (51949/500000)⟩⟩, ⟨.polynomial 23, [41, 74, 30, 38, 43, 35, 53], ⟨278, true, (166753/1000000)⟩⟩, ⟨.polynomial 24, [15, 96, 91], ⟨24, true, (347281/1000000)⟩⟩, ⟨.polynomial 25, [23, 94, 3], ⟨39, true, (462897/1000000)⟩⟩, ⟨.polynomial 26, [10, 96, 20], ⟨14, true, (430691/1000000)⟩⟩, ⟨.polynomial 30, [98, 96, 8], ⟨59, true, (1843/5000)⟩⟩, ⟨.polynomial 62, [11, 17, 5], ⟨58, true, (460151/1000000)⟩⟩]
def state21 : List Endpoint := [⟨58, true, (460151/1000000)⟩, ⟨59, true, (1843/5000)⟩, ⟨14, true, (430691/1000000)⟩, ⟨39, true, (462897/1000000)⟩, ⟨24, true, (347281/1000000)⟩, ⟨278, true, (166753/1000000)⟩, ⟨578, true, (51949/500000)⟩, ⟨369, true, (202509/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 32, [14, 93, 86], ⟨123, true, (368529/1000000)⟩⟩, ⟨.polynomial 71, [12, 94, 55], ⟨125, true, (5879/12500)⟩⟩, ⟨.polynomial 34, [27, 43, 82], ⟨148, true, (19693/50000)⟩⟩, ⟨.polynomial 64, [36, 70], ⟨234, true, (20607/125000)⟩⟩, ⟨.polynomial 37, [46, 65], ⟨279, true, (39283/200000)⟩⟩, ⟨.polynomial 38, [2, 60], ⟨489, true, (165787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [84, 102, 107, 26, 8, 42], ⟨147, true, (176787/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 5,1, false⟩, [85, 103, 108, 27, 60, 5, 91], ⟨157, true, (27409/125000)⟩⟩]
def state22 : List Endpoint := [⟨157, true, (27409/125000)⟩, ⟨147, true, (176787/1000000)⟩, ⟨489, true, (165787/1000000)⟩, ⟨279, true, (39283/200000)⟩, ⟨234, true, (20607/125000)⟩, ⟨148, true, (19693/50000)⟩, ⟨125, true, (5879/12500)⟩, ⟨123, true, (368529/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 5,9, false⟩, [86, 104, 109, 28, 9, 47, 90], ⟨579, true, (163579/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [86, 100, 107, 114, 112, 42, 40], ⟨356, true, (406629/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [87, 101, 108, 115, 36, 42, 92], ⟨456, true, (7951/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [87, 35, 112, 113, 111, 1, 0], ⟨567, true, (7491/50000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [87, 98, 111, 39, 30, 56, 92], ⟨678, true, (108381/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [84, 67, 112, 113, 114, 56, 6], ⟨467, true, (54249/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [83, 24, 112, 114, 117, 17], ⟨36, true, (16953/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [84, 25, 113, 115, 15, 52], ⟨68, true, (4551/25000)⟩⟩]
def state23 : List Endpoint := [⟨68, true, (4551/25000)⟩, ⟨36, true, (16953/100000)⟩, ⟨467, true, (54249/500000)⟩, ⟨678, true, (108381/1000000)⟩, ⟨567, true, (7491/50000)⟩, ⟨456, true, (7951/50000)⟩, ⟨356, true, (406629/1000000)⟩, ⟨579, true, (163579/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨68, true, (4551/25000)⟩, ⟨36, true, (16953/100000)⟩, ⟨467, true, (54249/500000)⟩, ⟨678, true, (108381/1000000)⟩, ⟨567, true, (7491/50000)⟩, ⟨356, true, (406629/1000000)⟩, ⟨579, true, (163579/1000000)⟩, ⟨157, true, (27409/125000)⟩, ⟨147, true, (176787/1000000)⟩, ⟨489, true, (165787/1000000)⟩, ⟨279, true, (39283/200000)⟩, ⟨234, true, (20607/125000)⟩, ⟨125, true, (5879/12500)⟩, ⟨123, true, (368529/1000000)⟩, ⟨59, true, (1843/5000)⟩, ⟨14, true, (430691/1000000)⟩, ⟨24, true, (347281/1000000)⟩, ⟨278, true, (166753/1000000)⟩, ⟨578, true, (51949/500000)⟩, ⟨369, true, (202509/1000000)⟩, ⟨168, true, (65121/500000)⟩, ⟨479, true, (6633/40000)⟩, ⟨256, true, (210811/1000000)⟩, ⟨236, true, (182529/1000000)⟩, ⟨179, true, (152583/1000000)⟩, ⟨138, true, (38667/200000)⟩, ⟨149, true, (128063/1000000)⟩, ⟨146, true, (102897/500000)⟩, ⟨468, true, (169979/500000)⟩, ⟨389, true, (75583/250000)⟩, ⟨245, true, (151051/500000)⟩, ⟨124, true, (360819/500000)⟩, ⟨239, true, (32777/125000)⟩, ⟨367, true, (18101/125000)⟩, ⟨127, true, (350971/1000000)⟩, ⟨356, false, (710521/1000000)⟩, ⟨189, false, (296194097187/500000000000)⟩, ⟨158, false, (160985308419/200000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨39, false, (51113619909/62500000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 27, 30, 31, 33, 37, 39, 45, 46, 48, 52, 54, 56, 58, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [48, 65, 72, 23, 12, 67], ⟨156, true, (5239/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [47, 9, 35, 75, 12, 70], ⟨347, true, (101787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [47, 23, 12, 76, 77, 70, 31], ⟨378, true, (116599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [46, 21, 20, 76, 86, 81, 3], ⟨67, true, (20743/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,8, false⟩, [46, 64, 74, 76, 79, 29, 33], ⟨368, true, (156927/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [46, 63, 15, 22, 35, 67, 66], ⟨457, true, (58181/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [45, 27, 70, 4, 19, 37, 77], ⟨127, true, (5513/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 28, 71, 5, 72, 34, 67], ⟨167, true, (106827/1000000)⟩⟩]
def state24 : List Endpoint := [⟨167, true, (106827/1000000)⟩, ⟨127, true, (5513/15625)⟩, ⟨457, true, (58181/500000)⟩, ⟨368, true, (156927/1000000)⟩, ⟨67, true, (20743/200000)⟩, ⟨378, true, (116599/1000000)⟩, ⟨347, true, (101787/1000000)⟩, ⟨156, true, (5239/31250)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [43, 12, 41, 74, 76, 70, 36], ⟨478, true, (31331/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [46, 68, 27, 16, 14, 74, 4], ⟨367, true, (2933/20000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 2,3, false⟩, [46, 68, 34, 69, 23, 85, 42], ⟨237, true, (162821/1000000)⟩⟩, ⟨.polynomial 42, [7, 14], ⟨89, true, (359473/500000)⟩⟩, ⟨.polynomial 43, [14, 4], ⟨124, true, (28887/40000)⟩⟩, ⟨.polynomial 45, [14, 89, 32], ⟨39, true, (465039/1000000)⟩⟩, ⟨.polynomial 47, [91, 10, 6], ⟨17, true, (151771/500000)⟩⟩, ⟨.polynomial 65, [92, 15, 35], ⟨18, true, (202641/500000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (202641/500000)⟩, ⟨17, true, (151771/500000)⟩, ⟨39, true, (465039/1000000)⟩, ⟨124, true, (28887/40000)⟩, ⟨89, true, (359473/500000)⟩, ⟨237, true, (162821/1000000)⟩, ⟨367, true, (2933/20000)⟩, ⟨478, true, (31331/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 48, [5, 89, 82], ⟨235, true, (348821/1000000)⟩⟩, ⟨.polynomial 49, [91, 90, 11], ⟨245, true, (151181/500000)⟩⟩, ⟨.polynomial 72, [40, 90, 17], ⟨125, true, (471459/1000000)⟩⟩, ⟨.polynomial 50, [85, 83, 25], ⟨359, true, (349579/1000000)⟩⟩, ⟨.polynomial 51, [17, 84, 78], ⟨389, true, (302599/1000000)⟩⟩, ⟨.polynomial 67, [23, 12, 24], ⟨468, true, (342203/1000000)⟩⟩, ⟨.polynomial 0, [106, 36, 104, 103, 75], ⟨25, true, (10331/40000)⟩⟩, ⟨.polynomial 2, [104, 99, 9, 101, 72], ⟨36, true, (169861/1000000)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (169861/1000000)⟩, ⟨25, true, (10331/40000)⟩, ⟨468, true, (342203/1000000)⟩, ⟨389, true, (302599/1000000)⟩, ⟨359, true, (349579/1000000)⟩, ⟨125, true, (471459/1000000)⟩, ⟨245, true, (151181/500000)⟩, ⟨235, true, (348821/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨36, true, (169861/1000000)⟩, ⟨25, true, (10331/40000)⟩, ⟨468, true, (342203/1000000)⟩, ⟨389, true, (302599/1000000)⟩, ⟨359, true, (349579/1000000)⟩, ⟨125, true, (471459/1000000)⟩, ⟨245, true, (151181/500000)⟩, ⟨235, true, (348821/1000000)⟩, ⟨18, true, (202641/500000)⟩, ⟨17, true, (151771/500000)⟩, ⟨124, true, (28887/40000)⟩, ⟨89, true, (359473/500000)⟩, ⟨367, true, (2933/20000)⟩, ⟨478, true, (31331/250000)⟩, ⟨127, true, (5513/15625)⟩, ⟨457, true, (58181/500000)⟩, ⟨378, true, (116599/1000000)⟩, ⟨489, true, (165787/1000000)⟩, ⟨234, true, (20607/125000)⟩, ⟨123, true, (368529/1000000)⟩, ⟨59, true, (1843/5000)⟩, ⟨14, true, (430691/1000000)⟩, ⟨24, true, (347281/1000000)⟩, ⟨149, true, (128063/1000000)⟩, ⟨356, false, (710521/1000000)⟩, ⟨189, false, (296194097187/500000000000)⟩, ⟨147, false, (377197/1000000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨125, false, (408233306541/500000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨124, false, (865781/1000000)⟩, ⟨245, false, (6714825723/12500000000)⟩, ⟨123, false, (612714079481/1000000000000)⟩, ⟨59, false, (37615082291/62500000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨15, false, (128275135029/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨13, false, (128275135029/200000000000)⟩, ⟨34, false, (161214342211/200000000000)⟩, ⟨29, false, (44992204291/100000000000)⟩, ⟨24, false, (606189520601/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (134219/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (158551/250000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (158551/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨37, true, (15747132263/62500000000)⟩, ⟨35, true, (158551/250000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 21, 33, 35, 37, 38, 39, 40, 50, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [22, 50, 21, 6, 34], ⟨45, true, (817/4000)⟩⟩, ⟨.polynomial 5, [22, 62, 67, 11, 45], ⟨147, true, (176869/1000000)⟩⟩, ⟨.polynomial 55, [20, 0, 63, 58, 36], ⟨347, true, (50901/500000)⟩⟩, ⟨.polynomial 6, [13, 55, 62, 59, 39], ⟨146, true, (51469/250000)⟩⟩, ⟨.polynomial 73, [23, 27, 62, 60, 38], ⟨139, true, (51777/200000)⟩⟩, ⟨.polynomial 7, [10, 57, 64, 59, 41], ⟨156, true, (167821/1000000)⟩⟩, ⟨.polynomial 10, [72, 20, 15, 67, 32], ⟨27, true, (20229/125000)⟩⟩, ⟨.polynomial 12, [15, 52, 18, 53, 32], ⟨78, true, (88247/500000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (88247/500000)⟩, ⟨27, true, (20229/125000)⟩, ⟨156, true, (167821/1000000)⟩, ⟨139, true, (51777/200000)⟩, ⟨146, true, (51469/250000)⟩, ⟨347, true, (50901/500000)⟩, ⟨147, true, (176869/1000000)⟩, ⟨45, true, (817/4000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [28, 25, 19, 56, 48], ⟨589, true, (82259/500000)⟩⟩, ⟨.polynomial 14, [28, 74, 61, 10, 68, 77, 48], ⟨236, true, (182847/1000000)⟩⟩, ⟨.polynomial 15, [16, 74, 60, 79, 20, 75, 42], ⟨46, true, (32997/250000)⟩⟩, ⟨.polynomial 16, [17, 20, 61, 4, 16, 77, 45], ⟨57, true, (181739/1000000)⟩⟩, ⟨.polynomial 19, [77, 7, 75, 66, 32, 64, 53], ⟨569, true, (36589/200000)⟩⟩, ⟨.polynomial 58, [4, 79, 24, 28, 33, 26, 51], ⟨479, true, (167111/1000000)⟩⟩, ⟨.polynomial 61, [13, 59, 62, 6, 34, 27, 54], ⟨578, true, (104909/1000000)⟩⟩, ⟨.polynomial 23, [33, 61, 25, 31, 34, 28, 43], ⟨278, true, (21039/125000)⟩⟩]
def state28 : List Endpoint := [⟨278, true, (21039/125000)⟩, ⟨578, true, (104909/1000000)⟩, ⟨479, true, (167111/1000000)⟩, ⟨569, true, (36589/200000)⟩, ⟨57, true, (181739/1000000)⟩, ⟨46, true, (32997/250000)⟩, ⟨236, true, (182847/1000000)⟩, ⟨589, true, (82259/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 26, [5, 80, 12], ⟨14, true, (26929/62500)⟩⟩, ⟨.polynomial 30, [82, 80, 4], ⟨59, true, (73789/200000)⟩⟩, ⟨.polynomial 62, [6, 10, 3], ⟨58, true, (231571/500000)⟩⟩, ⟨.polynomial 32, [9, 78, 71], ⟨123, true, (368847/1000000)⟩⟩, ⟨.polynomial 34, [18, 33, 66], ⟨148, true, (395193/1000000)⟩⟩, ⟨.polynomial 64, [28, 56], ⟨234, true, (41413/250000)⟩⟩, ⟨.polynomial 37, [36, 52], ⟨279, true, (12341/62500)⟩⟩, ⟨.polynomial 38, [2, 48], ⟨489, true, (41587/250000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (41587/250000)⟩, ⟨279, true, (12341/62500)⟩, ⟨234, true, (41413/250000)⟩, ⟨148, true, (395193/1000000)⟩, ⟨123, true, (368847/1000000)⟩, ⟨58, true, (231571/500000)⟩, ⟨59, true, (73789/200000)⟩, ⟨14, true, (26929/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 4,1, false⟩, [68, 85, 90, 17, 7, 34], ⟨147, true, (2764/15625)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 82, 88, 94, 93, 32, 29], ⟨356, true, (407967/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,5, false⟩, [69, 83, 89, 95, 25, 32, 74], ⟨456, true, (159271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,6, false⟩, [69, 24, 93, 94, 92, 1, 0], ⟨567, true, (150053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 80, 92, 28, 20, 44, 74], ⟨678, true, (6783/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [68, 23, 93, 94, 95, 44, 4], ⟨467, true, (13569/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [67, 17, 93, 95, 11, 41], ⟨68, true, (182663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 6, 45, 92, 9, 87], ⟨347, true, (10197/100000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (10197/100000)⟩, ⟨68, true, (182663/1000000)⟩, ⟨467, true, (13569/125000)⟩, ⟨678, true, (6783/62500)⟩, ⟨567, true, (150053/1000000)⟩, ⟨456, true, (159271/1000000)⟩, ⟨356, true, (407967/1000000)⟩, ⟨147, true, (2764/15625)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨347, true, (10197/100000)⟩, ⟨68, true, (182663/1000000)⟩, ⟨467, true, (13569/125000)⟩, ⟨678, true, (6783/62500)⟩, ⟨567, true, (150053/1000000)⟩, ⟨489, true, (41587/250000)⟩, ⟨279, true, (12341/62500)⟩, ⟨234, true, (41413/250000)⟩, ⟨123, true, (368847/1000000)⟩, ⟨59, true, (73789/200000)⟩, ⟨278, true, (21039/125000)⟩, ⟨578, true, (104909/1000000)⟩, ⟨479, true, (167111/1000000)⟩, ⟨146, true, (51469/250000)⟩, ⟨468, true, (342203/1000000)⟩, ⟨389, true, (302599/1000000)⟩, ⟨245, true, (151181/500000)⟩, ⟨124, true, (28887/40000)⟩, ⟨367, true, (2933/20000)⟩, ⟨356, false, (710521/1000000)⟩, ⟨349, false, (189657136173/250000000000)⟩, ⟨134, false, (865781/1000000)⟩, ⟨289, false, (104048776749/125000000000)⟩, ⟨129, false, (90098984783/200000000000)⟩, ⟨258, false, (38638468773/50000000000)⟩, ⟨249, false, (25779522099/31250000000)⟩, ⟨58, false, (173719622711/200000000000)⟩, ⟨49, false, (24307856259/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 8, 9, 10, 12, 14, 16, 17, 18, 28, 34, 35, 38, 42, 44, 56, 59, 60, 61, 62, 63, 65, 70, 72, 77, 78, 79, 80, 81, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 97, 98, 101] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [25, 12, 6, 41, 42, 36, 15], ⟨378, true, (116629/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [25, 12, 11, 41, 47, 45, 2], ⟨67, true, (10379/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [24, 30, 8, 12, 18, 34, 33], ⟨457, true, (116391/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [23, 15, 36, 3, 11, 20, 41], ⟨127, true, (2207/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [24, 16, 37, 4, 38, 17, 34], ⟨167, true, (106837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,8, true⟩, [24, 9, 23, 40, 41, 37, 19], ⟨478, true, (62809/500000)⟩⟩, ⟨.polynomial 42, [4, 9], ⟨89, true, (11237/15625)⟩⟩, ⟨.polynomial 43, [9, 2], ⟨124, true, (722239/1000000)⟩⟩]
def state31 : List Endpoint := [⟨124, true, (722239/1000000)⟩, ⟨89, true, (11237/15625)⟩, ⟨478, true, (62809/500000)⟩, ⟨167, true, (106837/1000000)⟩, ⟨127, true, (2207/6250)⟩, ⟨457, true, (116391/1000000)⟩, ⟨67, true, (10379/100000)⟩, ⟨378, true, (116629/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 49, [49, 48, 5], ⟨245, true, (302391/1000000)⟩⟩, ⟨.polynomial 51, [8, 42, 37], ⟨389, true, (302629/1000000)⟩⟩, ⟨.polynomial 56, [19, 15, 3, 41, 37], ⟨589, true, (41221/250000)⟩⟩, ⟨.polynomial 58, [0, 56, 4, 8, 20, 5, 37], ⟨479, true, (83689/500000)⟩⟩, ⟨.polynomial 23, [19, 41, 4, 11, 20, 6, 33], ⟨278, true, (168603/1000000)⟩⟩, ⟨.polynomial 37, [9, 36], ⟨279, true, (197617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [39, 2, 0, 55, 56, 50, 4], ⟨378, true, (14579/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [37, 43, 1, 2, 6, 47, 46], ⟨457, true, (58197/500000)⟩⟩]
def state32 : List Endpoint := [⟨457, true, (58197/500000)⟩, ⟨378, true, (14579/125000)⟩, ⟨279, true, (197617/1000000)⟩, ⟨278, true, (168603/1000000)⟩, ⟨479, true, (83689/500000)⟩, ⟨589, true, (41221/250000)⟩, ⟨389, true, (302629/1000000)⟩, ⟨245, true, (302391/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨457, true, (58197/500000)⟩, ⟨378, true, (14579/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 44, 45, 49, 50, 53, 55, 56, 57, 59, 60, 61] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [9, 8, 0], ⟨245, true, (151197/500000)⟩⟩, ⟨.polynomial 51, [2, 5, 3], ⟨389, true, (37829/125000)⟩⟩]
def state33 : List Endpoint := [⟨389, true, (37829/125000)⟩, ⟨245, true, (151197/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[7]), ((-23343/110000),[])]
def factor3 : Polynomial := [(1,[4]),(-1,[3])]
def factor4 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [((348803/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-37829/125000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1]), ((-5177/31250),[])]
def factor17 : Polynomial := [(-1,[3]), ((865781/1000000),[])]
def factor18 : Polynomial := [(1,[0]), ((-8213/62500),[])]
def factor19 : Polynomial := [(1,[4]), ((-158551/250000),[])]
def factor20 : Polynomial := [(-1,[0]), ((197137/500000),[])]
def factor21 : Polynomial := [(-1,[4]), ((174673/200000),[])]
def factor22 : Polynomial := [(-1,[1]), ((449443/1000000),[])]
def factor23 : Polynomial := [(-1,[5]), ((865781/1000000),[])]
def factor24 : Polynomial := [(1,[9]), ((-61073/125000),[])]
def factor25 : Polynomial := [(1,[8]), ((-121833/250000),[])]
def factor26 : Polynomial := [(-1,[13]), (1,[])]
def factor27 : Polynomial := [(-1,[12]), ((225329/500000),[])]
def factor28 : Polynomial := [(-1,[2]), ((174673/200000),[])]
def factor29 : Polynomial := [(1,[11]), ((-131401/1000000),[])]
def factor30 : Polynomial := [(1,[7]), ((-195189/500000),[])]
def factor31 : Polynomial := [(1,[6]), ((-153689/1000000),[])]
def factor32 : Polynomial := [(-1,[10]), (1,[])]
def factor33 : Polynomial := [(-1,[8]), ((195101/250000),[])]
def factor34 : Polynomial := [(-1,[9]), ((167361/250000),[])]
def factor35 : Polynomial := [(1,[10]), ((-826369/1000000),[])]
def factor36 : Polynomial := [(1,[13]), ((-21229/25000),[])]
def factor37 : Polynomial := [(1,[12]), ((-22559/125000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37], [(53,[16, 17]), (8,[18, 19]), (33,[20, 21]), (34,[22, 23]), (32,[16, 24]), (48,[18, 25]), (34,[16, 26]), (63,[18, 27]), (8,[28, 17]), (16,[28, 29]), (8,[28, 26]), (5,[17, 21]), (29,[21, 23]), (63,[21, 30]), (16,[19, 24]), (39,[23, 31]), (40,[23, 25]), (40,[23, 32]), (29,[31, 26]), (5,[33, 29]), (5,[34, 32]), (45,[33, 26]), (45,[24, 27]), (37,[35, 26]), (1,[32, 36]), (52,[29, 37]), (8,[0]), (29,[1]), (22,[17, 20]), (66,[2, 16]), (61,[2, 28]), (29,[2, 27]), (22,[3, 18]), (48,[4]), (63,[5]), (63,[6]), (5,[7]), (48,[8]), (16,[9]), (100,[10]), (34,[11]), (61,[12]), (8,[13]), (40,[14]), (45,[15])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state33, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := (p.lower_separation p.lowerP).2
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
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
  · have he := hb (⟨245, true, (151197/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((151197/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (37829/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((37829/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (5177/31250) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (865781/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (8213/62500) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (158551/250000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (197137/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (174673/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (449443/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (865781/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (61073/125000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (121833/250000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (225329/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (174673/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (131401/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (195189/500000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (153689/1000000) ≤ coords a h b c e f X 6 := by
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
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (195101/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (167361/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (826369/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (21229/25000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (22559/125000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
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
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  exact weighted_false p hbox hs hstate33


end Stage2

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨9,(61073/125000),false⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmppmmmppmph
