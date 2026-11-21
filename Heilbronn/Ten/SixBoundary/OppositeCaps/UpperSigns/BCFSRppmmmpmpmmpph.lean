module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmpmmpp

/-! The scalar contradiction of the BC/FS route Rppmmmpmpmmpph. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmpmmpph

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

open UpperSigns.BC_FS (base)

def splitBox : Box := [((31/251),(105311/250000)), ((31/251),(107387/250000)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((344221/1000000),(137531/200000)), ((43301/200000),(134121/250000)), ((1023537/2000000),(683693/1000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(12769/31250)), ((31/251),(108457/250000)), ((5197/6250),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((2161830309519/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-120225429919/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-4034491573/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-20512139063/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-26405853139/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((266908697/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-228544086237/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-494956399383/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((4029129593593/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-18994649163/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-105322325661/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-601891428901/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((851972980481/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb15 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,9) true) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb15
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht15⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((151349269601061/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb16 := (Bracket.fact (5,2,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((4715704288973/7843750000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((38656757449469/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨578, false, (12157262717/31500500000)⟩, ⟨389, false, (4718634757723/7843750000000)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (183092213/502000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12935578247/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (151349269601061/251000000000000)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨24, false, (9675983128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (22787522550531/62750000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (494956399383/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (13255377389/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,8) true (12157262717/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((12157262717/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (4718634757723/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((4718634757723/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (38656757449469/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((38656757449469/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (183092213/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((183092213/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (1049460721/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((1049460721/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12935578247/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12935578247/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (230060490086171/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((230060490086171/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (151349269601061/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((151349269601061/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12943903917/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12943903917/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (9692072128393/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((9692072128393/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (9675983128393/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((9675983128393/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (22787522550531/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-22787522550531/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (494956399383/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-494956399383/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (13255377389/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-13255377389/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (1,[169, 357]), (-1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 9 2 1 6 7
def clause : Clause := [[(-1,[126, 379]), (1,[167, 239]), (-1,[267, 139]), (-1,[127, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (-1,[179, 245]), (1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 51], ⟨167, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [79, 71, 55], ⟨25, true, (291199/1000000)⟩⟩, ⟨.polynomial 2, [17, 67, 25], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [16, 60, 34], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [86, 73, 2, 79, 23], ⟨28, true, (52267/500000)⟩⟩, ⟨.polynomial 5, [82, 70, 80, 76, 21], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [75, 72, 74, 73, 21], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [78, 71, 75, 72, 23], ⟨69, true, (230777/1000000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (230777/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (52267/500000)⟩, ⟨127, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩, ⟨25, true, (291199/1000000)⟩, ⟨167, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 60, 88, 64, 21], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [68, 60, 67, 62, 21], ⟨126, true, (191053/1000000)⟩⟩, ⟨.polynomial 10, [58, 50, 56, 54, 17], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [55, 48, 54, 53, 13], ⟨356, true, (146887/1000000)⟩⟩, ⟨.polynomial 12, [89, 66, 82, 75, 32], ⟨357, true, (4577/31250)⟩⟩, ⟨.polynomial 13, [90, 43, 6, 56, 18], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 14, [83, 46, 0, 47, 31], ⟨589, true, (61731/500000)⟩⟩, ⟨.polynomial 15, [59, 46, 56, 49, 22], ⟨157, true, (2259/20000)⟩⟩]
def state1 : List Endpoint := [⟨157, true, (2259/20000)⟩, ⟨589, true, (61731/500000)⟩, ⟨59, true, (53249/500000)⟩, ⟨357, true, (4577/31250)⟩, ⟨356, true, (146887/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨126, true, (191053/1000000)⟩, ⟨29, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [63, 46, 55, 50, 21], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 17, [7, 55, 68, 59, 16], ⟨236, true, (9549/100000)⟩⟩, ⟨.polynomial 18, [94, 72, 88, 80, 22], ⟨27, true, (71141/500000)⟩⟩, ⟨.polynomial 19, [81, 50, 76, 60, 25], ⟨127, true, (249223/1000000)⟩⟩, ⟨.polynomial 20, [77, 46, 70, 51, 16], ⟨478, true, (102863/1000000)⟩⟩, ⟨.polynomial 21, [62, 50, 59, 5, 25], ⟨167, true, (99941/1000000)⟩⟩, ⟨.polynomial 22, [17, 57, 86, 83, 30], ⟨38, true, (106911/1000000)⟩⟩, ⟨.polynomial 23, [18, 46, 88, 72, 38], ⟨268, true, (106911/1000000)⟩⟩]
def state2 : List Endpoint := [⟨268, true, (106911/1000000)⟩, ⟨38, true, (106911/1000000)⟩, ⟨167, true, (99941/1000000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨127, true, (249223/1000000)⟩, ⟨27, true, (71141/500000)⟩, ⟨236, true, (9549/100000)⟩, ⟨149, true, (2259/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [93, 47, 89, 9, 39], ⟨568, true, (234009/1000000)⟩⟩, ⟨.polynomial 25, [85, 47, 74, 61, 26], ⟨279, true, (150419/1000000)⟩⟩, ⟨.polynomial 26, [73, 77, 57, 8, 67, 84, 32], ⟨126, true, (238613/1000000)⟩⟩, ⟨.polynomial 27, [86, 65, 58, 9, 84, 69, 23], ⟨346, true, (24621/125000)⟩⟩, ⟨.polynomial 28, [59, 89, 8, 74, 85, 68, 41], ⟨378, true, (391/3125)⟩⟩, ⟨.polynomial 29, [102, 64, 94, 74, 101, 66, 47], ⟨468, true, (1303/12500)⟩⟩, ⟨.polynomial 30, [95, 62, 53, 104, 22, 63, 45], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 31, [96, 58, 54, 101, 95, 60, 31], ⟨69, true, (128437/500000)⟩⟩]
def state3 : List Endpoint := [⟨69, true, (128437/500000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (1303/12500)⟩, ⟨378, true, (391/3125)⟩, ⟨346, true, (24621/125000)⟩, ⟨126, true, (238613/1000000)⟩, ⟨279, true, (150419/1000000)⟩, ⟨568, true, (234009/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨69, true, (128437/500000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (1303/12500)⟩, ⟨378, true, (391/3125)⟩, ⟨346, true, (24621/125000)⟩, ⟨126, true, (238613/1000000)⟩, ⟨279, true, (150419/1000000)⟩, ⟨568, true, (234009/1000000)⟩, ⟨268, true, (106911/1000000)⟩, ⟨38, true, (106911/1000000)⟩, ⟨167, true, (99941/1000000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨127, true, (249223/1000000)⟩, ⟨27, true, (71141/500000)⟩, ⟨236, true, (9549/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨357, true, (4577/31250)⟩, ⟨356, true, (146887/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (52267/500000)⟩, ⟨69, false, (100899/200000)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨389, false, (4718634757723/7843750000000)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (183092213/502000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12935578247/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (151349269601061/251000000000000)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨24, false, (9675983128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 26, 27, 29, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 74, 76, 78, 79, 80, 81, 83, 86, 87, 88, 90, 93, 96, 97, 98, 101, 102, 105, 109, 111, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [75, 50, 46, 78, 74, 52, 23], ⟨578, true, (196509/1000000)⟩⟩, ⟨.polynomial 32, [63, 51, 60, 17, 62, 53, 28], ⟨169, true, (24731/200000)⟩⟩, ⟨.polynomial 33, [24, 49, 76, 70, 22, 50, 33], ⟨67, true, (47841/500000)⟩⟩, ⟨.polynomial 34, [22, 0, 80, 63, 12, 55, 45], ⟨678, true, (9731/100000)⟩⟩, ⟨.polynomial 35, [70, 14, 61, 64, 69, 56, 32], ⟨467, true, (100823/1000000)⟩⟩, ⟨.polynomial 36, [26, 2, 65], ⟨37, true, (291921/1000000)⟩⟩, ⟨.polynomial 37, [85, 81, 8], ⟨48, true, (907/3125)⟩⟩, ⟨.polynomial 38, [85, 4, 59], ⟨56, true, (140841/500000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (140841/500000)⟩, ⟨48, true, (907/3125)⟩, ⟨37, true, (291921/1000000)⟩, ⟨467, true, (100823/1000000)⟩, ⟨678, true, (9731/100000)⟩, ⟨67, true, (47841/500000)⟩, ⟨169, true, (24731/200000)⟩, ⟨578, true, (196509/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [86, 47, 7], ⟨78, false, (293493/500000)⟩⟩, ⟨.polynomial 40, [23, 79, 27], ⟨235, true, (335377/1000000)⟩⟩, ⟨.polynomial 41, [24, 78, 70], ⟨237, true, (28149/100000)⟩⟩, ⟨.polynomial 42, [83, 81, 12], ⟨245, true, (309163/1000000)⟩⟩, ⟨.polynomial 43, [48, 84, 17], ⟨146, false, (272441/500000)⟩⟩, ⟨.polynomial 44, [85, 81, 8], ⟨247, true, (286823/1000000)⟩⟩, ⟨.polynomial 45, [83, 20, 64], ⟨259, true, (336419/1000000)⟩⟩, ⟨.polynomial 46, [83, 23, 11], ⟨278, true, (297221/1000000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (297221/1000000)⟩, ⟨259, true, (336419/1000000)⟩, ⟨247, true, (286823/1000000)⟩, ⟨146, false, (272441/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨237, true, (28149/100000)⟩, ⟨235, true, (335377/1000000)⟩, ⟨78, false, (293493/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [33, 74, 66], ⟨359, true, (20779/62500)⟩⟩, ⟨.polynomial 48, [79, 77, 27], ⟨137, true, (285941/1000000)⟩⟩, ⟨.polynomial 49, [80, 77, 16], ⟨139, true, (61931/200000)⟩⟩, ⟨.polynomial 50, [22, 77, 64], ⟨389, true, (3889/12500)⟩⟩, ⟨.polynomial 51, [74, 15, 30], ⟨146, true, (73441/250000)⟩⟩, ⟨.polynomial 52, [75, 32, 70], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 53, [18, 69, 67], ⟨689, true, (28331/100000)⟩⟩, ⟨.polynomial 54, [8, 66], ⟨59, true, (26649/200000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (26649/200000)⟩, ⟨689, true, (28331/100000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (73441/250000)⟩, ⟨389, true, (3889/12500)⟩, ⟨139, true, (61931/200000)⟩, ⟨137, true, (285941/1000000)⟩, ⟨359, true, (20779/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [13, 59], ⟨234, true, (77693/500000)⟩⟩, ⟨.polynomial 56, [8, 50], ⟨589, true, (136957/1000000)⟩⟩, ⟨.polynomial 57, [1], ⟨123, true, (77693/500000)⟩⟩, ⟨.polynomial 58, [92], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 59, [91], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [73, 101, 108, 110, 72, 69], ⟨56, false, (52243/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [73, 99, 108, 43, 112, 72], ⟨37, false, (29931/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [74, 100, 109, 44, 111, 21], ⟨357, true, (154951/1000000)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (154951/1000000)⟩, ⟨37, false, (29931/50000)⟩, ⟨56, false, (52243/100000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (77693/500000)⟩, ⟨589, true, (136957/1000000)⟩, ⟨234, true, (77693/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 50, 24, 53, 108, 13, 85], ⟨169, true, (162627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 1, 111, 27, 26, 97, 89], ⟨478, true, (127869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 94, 31, 55, 27, 98, 0], ⟨468, true, (16207/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 87, 32, 113, 28, 91, 0], ⟨478, true, (33659/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [75, 43, 111, 28, 116, 45], ⟨36, true, (53997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [28, 33, 112, 34, 119, 26, 110], ⟨236, true, (122863/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [76, 15, 38, 113, 77, 14], ⟨56, false, (486047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [77, 16, 39, 114, 61, 106], ⟨268, true, (4297/40000)⟩⟩]
def state8 : List Endpoint := [⟨268, true, (4297/40000)⟩, ⟨56, false, (486047/1000000)⟩, ⟨236, true, (122863/1000000)⟩, ⟨36, true, (53997/500000)⟩, ⟨478, true, (33659/250000)⟩, ⟨468, true, (16207/125000)⟩, ⟨478, true, (127869/1000000)⟩, ⟨169, true, (162627/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨268, true, (4297/40000)⟩, ⟨56, false, (486047/1000000)⟩, ⟨236, true, (122863/1000000)⟩, ⟨36, true, (53997/500000)⟩, ⟨478, true, (33659/250000)⟩, ⟨169, true, (162627/1000000)⟩, ⟨357, true, (154951/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (77693/500000)⟩, ⟨589, true, (136957/1000000)⟩, ⟨234, true, (77693/500000)⟩, ⟨689, true, (28331/100000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (73441/250000)⟩, ⟨389, true, (3889/12500)⟩, ⟨137, true, (285941/1000000)⟩, ⟨278, true, (297221/1000000)⟩, ⟨247, true, (286823/1000000)⟩, ⟨146, false, (272441/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨56, true, (140841/500000)⟩, ⟨467, true, (100823/1000000)⟩, ⟨678, true, (9731/100000)⟩, ⟨67, true, (47841/500000)⟩, ⟨69, true, (128437/500000)⟩, ⟨346, true, (24621/125000)⟩, ⟨279, true, (150419/1000000)⟩, ⟨167, true, (99941/1000000)⟩, ⟨127, true, (249223/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12935578247/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 24, 26, 27, 28, 32, 35, 36, 37, 40, 44, 46, 50, 52, 55, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 85, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 122] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [43, 12, 25, 72, 74, 10], ⟨568, true, (119427/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [42, 55, 30, 19, 42], ⟨127, false, (15521/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [43, 56, 31, 20, 11, 37], ⟨137, false, (60023/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 57, 32, 21, 72, 33], ⟨479, true, (55299/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [44, 26, 70, 74, 73, 31], ⟨269, true, (171357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [44, 1, 32, 23, 76, 68, 20], ⟨378, true, (164377/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [42, 18, 1, 6, 26, 62, 61], ⟨456, true, (16287/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [43, 55, 34, 24, 27, 63, 62], ⟨457, true, (23187/200000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (23187/200000)⟩, ⟨456, true, (16287/100000)⟩, ⟨378, true, (164377/1000000)⟩, ⟨269, true, (171357/1000000)⟩, ⟨479, true, (55299/500000)⟩, ⟨137, false, (60023/125000)⟩, ⟨127, false, (15521/31250)⟩, ⟨568, true, (119427/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [43, 22, 69, 34, 15, 16], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 37, 69, 70, 71, 15], ⟨356, true, (164421/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 38, 70, 71, 73, 23, 14], ⟨468, true, (138997/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [30, 39, 33, 65, 66, 64, 62], ⟨579, true, (62373/500000)⟩⟩, ⟨.polynomial 60, [64, 35], ⟨58, true, (17429/25000)⟩⟩, ⟨.polynomial 61, [37, 62], ⟨89, true, (173883/250000)⟩⟩, ⟨.polynomial 0, [80, 42], ⟨124, true, (699791/1000000)⟩⟩, ⟨.polynomial 62, [75, 37], ⟨134, true, (700673/1000000)⟩⟩]
def state10 : List Endpoint := [⟨134, true, (700673/1000000)⟩, ⟨124, true, (699791/1000000)⟩, ⟨89, true, (173883/250000)⟩, ⟨58, true, (17429/25000)⟩, ⟨579, true, (62373/500000)⟩, ⟨468, true, (138997/1000000)⟩, ⟨356, true, (164421/1000000)⟩, ⟨456, false, (273533/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [19, 41, 75], ⟨39, true, (114467/250000)⟩⟩, ⟨.polynomial 64, [93, 89, 6], ⟨48, true, (324997/1000000)⟩⟩, ⟨.polynomial 65, [20, 84, 78], ⟨237, true, (308863/1000000)⟩⟩, ⟨.polynomial 66, [21, 14, 78], ⟨239, true, (19361/50000)⟩⟩, ⟨.polynomial 67, [90, 88, 13], ⟨245, true, (34887/100000)⟩⟩, ⟨.polynomial 68, [89, 21, 20], ⟨258, true, (439279/1000000)⟩⟩, ⟨.polynomial 69, [28, 80, 10], ⟨359, true, (372697/1000000)⟩⟩, ⟨.polynomial 70, [84, 82, 28], ⟨139, true, (348627/1000000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (348627/1000000)⟩, ⟨359, true, (372697/1000000)⟩, ⟨258, true, (439279/1000000)⟩, ⟨245, true, (34887/100000)⟩, ⟨239, true, (19361/50000)⟩, ⟨237, true, (308863/1000000)⟩, ⟨48, true, (324997/1000000)⟩, ⟨39, true, (114467/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 71, [18, 82, 72], ⟨389, true, (350377/1000000)⟩⟩, ⟨.polynomial 72, [79, 29, 75], ⟨148, true, (80159/250000)⟩⟩, ⟨.polynomial 73, [48, 22, 75], ⟨469, true, (304421/1000000)⟩⟩, ⟨.polynomial 74, [79, 15, 76], ⟨569, true, (155373/500000)⟩⟩, ⟨.polynomial 75, [39, 82, 46, 12, 69], ⟨347, true, (122887/500000)⟩⟩, ⟨.polynomial 76, [85, 1, 84, 28, 20], ⟨589, true, (186861/1000000)⟩⟩, ⟨.polynomial 16, [14, 83, 6, 87, 63], ⟨149, true, (123469/1000000)⟩⟩, ⟨.polynomial 77, [107, 99, 52, 101, 22], ⟨26, true, (12739/100000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (12739/100000)⟩, ⟨149, true, (123469/1000000)⟩, ⟨589, true, (186861/1000000)⟩, ⟨347, true, (122887/500000)⟩, ⟨569, true, (155373/500000)⟩, ⟨469, true, (304421/1000000)⟩, ⟨148, true, (80159/250000)⟩, ⟨389, true, (350377/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 78, [102, 22, 100, 58, 23], ⟨236, true, (12287/100000)⟩⟩, ⟨.polynomial 79, [103, 32, 101, 22, 24], ⟨268, true, (128467/1000000)⟩⟩, ⟨.polynomial 80, [104, 6, 102, 7, 25], ⟨269, true, (104577/500000)⟩⟩, ⟨.polynomial 19, [16, 89, 53, 51, 69], ⟨127, true, (265913/1000000)⟩⟩, ⟨.polynomial 81, [107, 61, 11, 4, 16, 108, 72], ⟨36, true, (23853/200000)⟩⟩, ⟨.polynomial 82, [85, 105, 49, 104, 86, 15, 74], ⟨678, true, (100731/1000000)⟩⟩, ⟨.polynomial 26, [22, 104, 92, 5, 54, 108, 72], ⟨126, true, (30971/125000)⟩⟩, ⟨.polynomial 27, [24, 99, 93, 6, 57, 100, 37], ⟨346, true, (103873/500000)⟩⟩]
def state13 : List Endpoint := [⟨346, true, (103873/500000)⟩, ⟨126, true, (30971/125000)⟩, ⟨678, true, (100731/1000000)⟩, ⟨36, true, (23853/200000)⟩, ⟨127, true, (265913/1000000)⟩, ⟨269, true, (104577/500000)⟩, ⟨268, true, (128467/1000000)⟩, ⟨236, true, (12287/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨346, true, (103873/500000)⟩, ⟨126, true, (30971/125000)⟩, ⟨678, true, (100731/1000000)⟩, ⟨36, true, (23853/200000)⟩, ⟨127, true, (265913/1000000)⟩, ⟨269, true, (104577/500000)⟩, ⟨268, true, (128467/1000000)⟩, ⟨236, true, (12287/100000)⟩, ⟨149, true, (123469/1000000)⟩, ⟨589, true, (186861/1000000)⟩, ⟨347, true, (122887/500000)⟩, ⟨569, true, (155373/500000)⟩, ⟨148, true, (80159/250000)⟩, ⟨389, true, (350377/1000000)⟩, ⟨139, true, (348627/1000000)⟩, ⟨359, true, (372697/1000000)⟩, ⟨245, true, (34887/100000)⟩, ⟨48, true, (324997/1000000)⟩, ⟨39, true, (114467/250000)⟩, ⟨134, true, (700673/1000000)⟩, ⟨89, true, (173883/250000)⟩, ⟨58, true, (17429/25000)⟩, ⟨579, true, (62373/500000)⟩, ⟨468, true, (138997/1000000)⟩, ⟨356, true, (164421/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨457, true, (23187/200000)⟩, ⟨56, false, (486047/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨689, true, (28331/100000)⟩, ⟨146, false, (272441/500000)⟩, ⟨56, true, (140841/500000)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12935578247/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 41, 47, 52, 59, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 83, [31, 58, 52, 18, 74, 59, 33], ⟨67, true, (51413/500000)⟩⟩, ⟨.polynomial 84, [2, 59, 67, 15, 5, 60, 44], ⟨167, true, (106501/1000000)⟩⟩, ⟨.polynomial 85, [26, 56, 54, 21, 62, 59, 32], ⟨357, true, (168733/1000000)⟩⟩, ⟨.polynomial 86, [56, 13, 17, 29, 18, 57, 37], ⟨479, true, (22347/200000)⟩⟩, ⟨.polynomial 31, [76, 26, 33, 78, 24, 56, 36], ⟨69, true, (66483/250000)⟩⟩, ⟨.polynomial 35, [69, 3, 62, 65, 24, 57, 39], ⟨467, true, (12807/125000)⟩⟩, ⟨.polynomial 87, [22, 56, 74, 2, 76, 28, 31], ⟨279, true, (24877/125000)⟩⟩, ⟨.polynomial 88, [10, 2, 66], ⟨39, true, (478197/1000000)⟩⟩]
def state14 : List Endpoint := [⟨39, true, (478197/1000000)⟩, ⟨279, true, (24877/125000)⟩, ⟨467, true, (12807/125000)⟩, ⟨69, true, (66483/250000)⟩, ⟨479, true, (22347/200000)⟩, ⟨357, true, (168733/1000000)⟩, ⟨167, true, (106501/1000000)⟩, ⟨67, true, (51413/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [82, 7, 60], ⟨56, true, (144413/500000)⟩⟩, ⟨.polynomial 41, [16, 75, 69], ⟨237, true, (30887/100000)⟩⟩, ⟨.polynomial 89, [17, 15, 69], ⟨239, true, (6641/15625)⟩⟩, ⟨.polynomial 43, [53, 81, 12], ⟨146, false, (535727/1000000)⟩⟩, ⟨.polynomial 44, [82, 78, 6], ⟨247, true, (36057/125000)⟩⟩, ⟨.polynomial 45, [80, 6, 35], ⟨259, true, (208381/500000)⟩⟩, ⟨.polynomial 46, [80, 20, 16], ⟨278, true, (161099/500000)⟩⟩, ⟨.polynomial 48, [76, 75, 13], ⟨137, true, (292501/1000000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (292501/1000000)⟩, ⟨278, true, (161099/500000)⟩, ⟨259, true, (208381/500000)⟩, ⟨247, true, (36057/125000)⟩, ⟨146, false, (535727/1000000)⟩, ⟨239, true, (6641/15625)⟩, ⟨237, true, (30887/100000)⟩, ⟨56, true, (144413/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 51, [70, 10, 14], ⟨146, true, (301957/1000000)⟩⟩, ⟨.polynomial 53, [19, 67, 66], ⟨689, true, (286731/1000000)⟩⟩, ⟨.polynomial 54, [4, 66], ⟨59, true, (82533/500000)⟩⟩, ⟨.polynomial 55, [9, 60], ⟨234, true, (170501/1000000)⟩⟩, ⟨.polynomial 57, [0], ⟨123, true, (170501/1000000)⟩⟩, ⟨.polynomial 58, [40], ⟨145, false, (299327/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 46, 13, 25, 95, 36, 75], ⟨169, true, (35447/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [50, 75, 22, 97, 40, 79, 46], ⟨478, true, (146191/1000000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (146191/1000000)⟩, ⟨169, true, (35447/200000)⟩, ⟨145, false, (299327/1000000)⟩, ⟨123, true, (170501/1000000)⟩, ⟨234, true, (170501/1000000)⟩, ⟨59, true, (82533/500000)⟩, ⟨689, true, (286731/1000000)⟩, ⟨146, true, (301957/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [68, 6, 19, 96, 69, 5], ⟨56, false, (479249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 7, 20, 97, 101, 96, 14], ⟨236, true, (128229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [70, 8, 21, 98, 47, 35], ⟨568, true, (247891/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [69, 81, 31, 14, 69], ⟨127, false, (495039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [70, 82, 32, 15, 8, 47], ⟨347, true, (248683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [71, 83, 33, 16, 8, 65], ⟨137, false, (119237/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 84, 34, 17, 99, 38], ⟨479, true, (11427/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 0, 24, 18, 102, 94, 44], ⟨378, true, (177703/1000000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (177703/1000000)⟩, ⟨479, true, (11427/100000)⟩, ⟨137, false, (119237/250000)⟩, ⟨347, true, (248683/1000000)⟩, ⟨127, false, (495039/1000000)⟩, ⟨568, true, (247891/1000000)⟩, ⟨236, true, (128229/1000000)⟩, ⟨56, false, (479249/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨378, true, (177703/1000000)⟩, ⟨479, true, (11427/100000)⟩, ⟨137, false, (119237/250000)⟩, ⟨347, true, (248683/1000000)⟩, ⟨127, false, (495039/1000000)⟩, ⟨568, true, (247891/1000000)⟩, ⟨236, true, (128229/1000000)⟩, ⟨56, false, (479249/1000000)⟩, ⟨478, true, (146191/1000000)⟩, ⟨169, true, (35447/200000)⟩, ⟨145, false, (299327/1000000)⟩, ⟨689, true, (286731/1000000)⟩, ⟨146, true, (301957/1000000)⟩, ⟨137, true, (292501/1000000)⟩, ⟨278, true, (161099/500000)⟩, ⟨247, true, (36057/125000)⟩, ⟨146, false, (535727/1000000)⟩, ⟨56, true, (144413/500000)⟩, ⟨39, true, (478197/1000000)⟩, ⟨279, true, (24877/125000)⟩, ⟨467, true, (12807/125000)⟩, ⟨69, true, (66483/250000)⟩, ⟨357, true, (168733/1000000)⟩, ⟨167, true, (106501/1000000)⟩, ⟨67, true, (51413/500000)⟩, ⟨346, true, (103873/500000)⟩, ⟨678, true, (100731/1000000)⟩, ⟨269, true, (104577/500000)⟩, ⟨268, true, (128467/1000000)⟩, ⟨149, true, (123469/1000000)⟩, ⟨569, true, (155373/500000)⟩, ⟨148, true, (80159/250000)⟩, ⟨245, true, (34887/100000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12935578247/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 37, 38, 40, 43, 44, 48, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [39, 11, 27, 28, 32, 58, 57], ⟨456, true, (176703/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [40, 52, 20, 15, 33, 59, 58], ⟨457, true, (30037/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [40, 14, 64, 27, 35, 12], ⟨456, false, (271951/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 26, 64, 65, 66, 25], ⟨356, true, (5257/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 27, 65, 66, 68, 35, 12], ⟨468, true, (73879/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 28, 25, 61, 62, 60, 35], ⟨579, true, (130799/1000000)⟩⟩, ⟨.polynomial 60, [60, 32], ⟨58, true, (700581/1000000)⟩⟩, ⟨.polynomial 61, [31, 59], ⟨89, true, (175669/250000)⟩⟩]
def state18 : List Endpoint := [⟨89, true, (175669/250000)⟩, ⟨58, true, (700581/1000000)⟩, ⟨579, true, (130799/1000000)⟩, ⟨468, true, (73879/500000)⟩, ⟨356, true, (5257/31250)⟩, ⟨456, false, (271951/1000000)⟩, ⟨457, true, (30037/250000)⟩, ⟨456, true, (176703/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 0, [74, 31], ⟨124, true, (706351/1000000)⟩⟩, ⟨.polynomial 62, [70, 29], ⟨134, true, (351153/500000)⟩⟩, ⟨.polynomial 64, [85, 82, 5], ⟨48, true, (166879/500000)⟩⟩, ⟨.polynomial 90, [17, 79, 7], ⟨235, true, (389453/1000000)⟩⟩, ⟨.polynomial 65, [18, 78, 73], ⟨237, true, (314229/1000000)⟩⟩, ⟨.polynomial 66, [19, 40, 73], ⟨239, true, (430383/1000000)⟩⟩, ⟨.polynomial 67, [84, 82, 13], ⟨245, true, (362703/1000000)⟩⟩, ⟨.polynomial 68, [83, 43, 20], ⟨258, true, (234679/500000)⟩⟩]
def state19 : List Endpoint := [⟨258, true, (234679/500000)⟩, ⟨245, true, (362703/1000000)⟩, ⟨239, true, (430383/1000000)⟩, ⟨237, true, (314229/1000000)⟩, ⟨235, true, (389453/1000000)⟩, ⟨48, true, (166879/500000)⟩, ⟨134, true, (351153/500000)⟩, ⟨124, true, (706351/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 91, [19, 75, 17], ⟨349, true, (455953/1000000)⟩⟩, ⟨.polynomial 69, [39, 76, 11], ⟨359, true, (98133/250000)⟩⟩, ⟨.polynomial 70, [80, 78, 27], ⟨139, true, (72647/200000)⟩⟩, ⟨.polynomial 71, [19, 78, 70], ⟨389, true, (363703/1000000)⟩⟩, ⟨.polynomial 72, [76, 28, 73], ⟨148, true, (332191/1000000)⟩⟩, ⟨.polynomial 73, [41, 22, 73], ⟨469, true, (154863/500000)⟩⟩, ⟨.polynomial 74, [76, 16, 74], ⟨569, true, (316799/1000000)⟩⟩, ⟨.polynomial 92, [8, 52, 14, 80, 65], ⟨145, true, (126039/1000000)⟩⟩]
def state20 : List Endpoint := [⟨145, true, (126039/1000000)⟩, ⟨569, true, (316799/1000000)⟩, ⟨469, true, (154863/500000)⟩, ⟨148, true, (332191/1000000)⟩, ⟨389, true, (363703/1000000)⟩, ⟨139, true, (72647/200000)⟩, ⟨359, true, (98133/250000)⟩, ⟨349, true, (455953/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 76, [82, 1, 81, 29, 21], ⟨589, true, (48277/250000)⟩⟩, ⟨.polynomial 16, [15, 80, 6, 1, 61], ⟨149, true, (507/4000)⟩⟩, ⟨.polynomial 77, [101, 94, 43, 96, 23], ⟨26, true, (65287/500000)⟩⟩, ⟨.polynomial 78, [97, 23, 95, 52, 24], ⟨236, true, (128571/1000000)⟩⟩, ⟨.polynomial 79, [98, 33, 96, 23, 25], ⟨268, true, (135301/1000000)⟩⟩, ⟨.polynomial 80, [99, 6, 97, 7, 26], ⟨269, true, (107127/500000)⟩⟩, ⟨.polynomial 19, [17, 86, 45, 43, 67], ⟨127, true, (272777/1000000)⟩⟩, ⟨.polynomial 81, [102, 52, 11, 4, 17, 103, 70], ⟨36, true, (2001/15625)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (2001/15625)⟩, ⟨127, true, (272777/1000000)⟩, ⟨269, true, (107127/500000)⟩, ⟨268, true, (135301/1000000)⟩, ⟨236, true, (128571/1000000)⟩, ⟨26, true, (65287/500000)⟩, ⟨149, true, (507/4000)⟩, ⟨589, true, (48277/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 93, [22, 99, 88, 20, 45, 17, 73], ⟨347, true, (252801/1000000)⟩⟩, ⟨.polynomial 82, [84, 101, 44, 100, 85, 17, 73], ⟨678, true, (104869/1000000)⟩⟩, ⟨.polynomial 26, [24, 100, 90, 6, 47, 104, 71], ⟨126, true, (25087/100000)⟩⟩, ⟨.polynomial 27, [26, 96, 91, 7, 50, 97, 39], ⟨346, true, (105521/500000)⟩⟩, ⟨.polynomial 83, [53, 95, 90, 54, 110, 96, 71], ⟨67, true, (106219/1000000)⟩⟩, ⟨.polynomial 94, [107, 96, 103, 20, 52, 97, 82], ⟨467, true, (51713/500000)⟩⟩, ⟨.polynomial 84, [3, 97, 104, 19, 7, 98, 83], ⟨167, true, (3423/31250)⟩⟩, ⟨.polynomial 85, [35, 95, 93, 29, 100, 15, 55], ⟨357, true, (173/1000)⟩⟩]
def state22 : List Endpoint := [⟨357, true, (173/1000)⟩, ⟨167, true, (3423/31250)⟩, ⟨467, true, (51713/500000)⟩, ⟨67, true, (106219/1000000)⟩, ⟨346, true, (105521/500000)⟩, ⟨126, true, (25087/100000)⟩, ⟨678, true, (104869/1000000)⟩, ⟨347, true, (252801/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨357, true, (173/1000)⟩, ⟨167, true, (3423/31250)⟩, ⟨467, true, (51713/500000)⟩, ⟨67, true, (106219/1000000)⟩, ⟨346, true, (105521/500000)⟩, ⟨126, true, (25087/100000)⟩, ⟨678, true, (104869/1000000)⟩, ⟨347, true, (252801/1000000)⟩, ⟨36, true, (2001/15625)⟩, ⟨127, true, (272777/1000000)⟩, ⟨269, true, (107127/500000)⟩, ⟨268, true, (135301/1000000)⟩, ⟨236, true, (128571/1000000)⟩, ⟨149, true, (507/4000)⟩, ⟨589, true, (48277/250000)⟩, ⟨145, true, (126039/1000000)⟩, ⟨569, true, (316799/1000000)⟩, ⟨148, true, (332191/1000000)⟩, ⟨389, true, (363703/1000000)⟩, ⟨139, true, (72647/200000)⟩, ⟨359, true, (98133/250000)⟩, ⟨245, true, (362703/1000000)⟩, ⟨48, true, (166879/500000)⟩, ⟨134, true, (351153/500000)⟩, ⟨89, true, (175669/250000)⟩, ⟨58, true, (700581/1000000)⟩, ⟨579, true, (130799/1000000)⟩, ⟨468, true, (73879/500000)⟩, ⟨356, true, (5257/31250)⟩, ⟨456, false, (271951/1000000)⟩, ⟨457, true, (30037/250000)⟩, ⟨56, false, (479249/1000000)⟩, ⟨145, false, (299327/1000000)⟩, ⟨689, true, (286731/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 25, 29, 30, 32, 33, 34, 35, 36, 37, 38, 47, 50, 51, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [54, 7, 19, 30, 20, 55, 37], ⟨479, true, (14783/125000)⟩⟩, ⟨.polynomial 31, [72, 27, 34, 74, 25, 54, 36], ⟨69, true, (269937/1000000)⟩⟩, ⟨.polynomial 87, [23, 53, 69, 1, 71, 28, 31], ⟨279, true, (209207/1000000)⟩⟩, ⟨.polynomial 88, [11, 1, 62], ⟨39, true, (491001/1000000)⟩⟩, ⟨.polynomial 38, [77, 7, 57], ⟨56, true, (292219/1000000)⟩⟩, ⟨.polynomial 41, [17, 70, 65], ⟨237, true, (314571/1000000)⟩⟩, ⟨.polynomial 89, [18, 16, 65], ⟨239, true, (17433/40000)⟩⟩, ⟨.polynomial 95, [28, 50, 39], ⟨125, false, (813119/1000000)⟩⟩]
def state23 : List Endpoint := [⟨125, false, (813119/1000000)⟩, ⟨239, true, (17433/40000)⟩, ⟨237, true, (314571/1000000)⟩, ⟨56, true, (292219/1000000)⟩, ⟨39, true, (491001/1000000)⟩, ⟨279, true, (209207/1000000)⟩, ⟨69, true, (269937/1000000)⟩, ⟨479, true, (14783/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 43, [51, 77, 13], ⟨146, false, (4261/8000)⟩⟩, ⟨.polynomial 44, [78, 74, 11], ⟨247, true, (144713/500000)⟩⟩, ⟨.polynomial 45, [76, 7, 36], ⟨259, true, (216503/500000)⟩⟩, ⟨.polynomial 46, [76, 22, 17], ⟨278, true, (33317/100000)⟩⟩, ⟨.polynomial 96, [19, 70, 11], ⟨349, true, (92813/200000)⟩⟩, ⟨.polynomial 48, [74, 73, 14], ⟨137, true, (18471/62500)⟩⟩, ⟨.polynomial 51, [69, 16, 15], ⟨146, true, (152981/500000)⟩⟩, ⟨.polynomial 97, [17, 14, 66], ⟨469, true, (31469/100000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (31469/100000)⟩, ⟨146, true, (152981/500000)⟩, ⟨137, true, (18471/62500)⟩, ⟨349, true, (92813/200000)⟩, ⟨278, true, (33317/100000)⟩, ⟨259, true, (216503/500000)⟩, ⟨247, true, (144713/500000)⟩, ⟨146, false, (4261/8000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 53, [22, 67, 66], ⟨689, true, (290869/1000000)⟩⟩, ⟨.polynomial 54, [6, 66], ⟨59, true, (343/2000)⟩⟩, ⟨.polynomial 55, [12, 60], ⟨234, true, (10853/62500)⟩⟩, ⟨.polynomial 57, [0], ⟨123, true, (10853/62500)⟩⟩, ⟨.polynomial 58, [35], ⟨134, false, (873961/1000000)⟩⟩, ⟨.polynomial 58, [44], ⟨145, false, (148847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 50, 17, 30, 94, 41, 76], ⟨169, true, (36619/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 76, 26, 96, 45, 80, 50], ⟨478, true, (30069/200000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (30069/200000)⟩, ⟨169, true, (36619/200000)⟩, ⟨145, false, (148847/500000)⟩, ⟨134, false, (873961/1000000)⟩, ⟨123, true, (10853/62500)⟩, ⟨234, true, (10853/62500)⟩, ⟨59, true, (343/2000)⟩, ⟨689, true, (290869/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [69, 7, 22, 95, 70, 6], ⟨56, false, (474429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [70, 8, 23, 96, 100, 95, 18], ⟨236, true, (207/1600)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [71, 9, 24, 97, 51, 40], ⟨568, true, (252981/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 82, 36, 17, 70], ⟨127, false, (494069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [71, 83, 37, 18, 8, 7], ⟨137, false, (59277/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 28, 26, 19, 99, 92, 47], ⟨378, true, (45597/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 13, 40, 41, 51, 87, 86], ⟨456, true, (91251/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 81, 28, 19, 52, 88, 87], ⟨457, true, (7601/62500)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (7601/62500)⟩, ⟨456, true, (91251/500000)⟩, ⟨378, true, (45597/250000)⟩, ⟨137, false, (59277/125000)⟩, ⟨127, false, (494069/1000000)⟩, ⟨568, true, (252981/1000000)⟩, ⟨236, true, (207/1600)⟩, ⟨56, false, (474429/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨457, true, (7601/62500)⟩, ⟨456, true, (91251/500000)⟩, ⟨378, true, (45597/250000)⟩, ⟨137, false, (59277/125000)⟩, ⟨127, false, (494069/1000000)⟩, ⟨568, true, (252981/1000000)⟩, ⟨236, true, (207/1600)⟩, ⟨56, false, (474429/1000000)⟩, ⟨478, true, (30069/200000)⟩, ⟨169, true, (36619/200000)⟩, ⟨145, false, (148847/500000)⟩, ⟨134, false, (873961/1000000)⟩, ⟨689, true, (290869/1000000)⟩, ⟨469, true, (31469/100000)⟩, ⟨146, true, (152981/500000)⟩, ⟨137, true, (18471/62500)⟩, ⟨349, true, (92813/200000)⟩, ⟨247, true, (144713/500000)⟩, ⟨146, false, (4261/8000)⟩, ⟨125, false, (813119/1000000)⟩, ⟨56, true, (292219/1000000)⟩, ⟨39, true, (491001/1000000)⟩, ⟨69, true, (269937/1000000)⟩, ⟨357, true, (173/1000)⟩, ⟨167, true, (3423/31250)⟩, ⟨467, true, (51713/500000)⟩, ⟨67, true, (106219/1000000)⟩, ⟨346, true, (105521/500000)⟩, ⟨678, true, (104869/1000000)⟩, ⟨347, true, (252801/1000000)⟩, ⟨269, true, (107127/500000)⟩, ⟨268, true, (135301/1000000)⟩, ⟨149, true, (507/4000)⟩, ⟨569, true, (316799/1000000)⟩, ⟨148, true, (332191/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 22, 23, 24, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 42, 43, 45, 48, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 14, 62, 27, 35, 10], ⟨456, false, (271433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [12, 57, 16, 30, 36, 11], ⟨457, false, (100061/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 26, 63, 64, 65, 25], ⟨356, true, (17003/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 27, 64, 65, 67, 37, 11], ⟨468, true, (75577/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 28, 29, 60, 61, 59, 37], ⟨579, true, (33019/250000)⟩⟩, ⟨.polynomial 60, [59, 33], ⟨58, true, (704719/1000000)⟩⟩, ⟨.polynomial 61, [32, 58], ⟨89, true, (706069/1000000)⟩⟩, ⟨.polynomial 0, [73, 31], ⟨124, true, (354693/500000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (354693/500000)⟩, ⟨89, true, (706069/1000000)⟩, ⟨58, true, (704719/1000000)⟩, ⟨579, true, (33019/250000)⟩, ⟨468, true, (75577/500000)⟩, ⟨356, true, (17003/100000)⟩, ⟨457, false, (100061/500000)⟩, ⟨456, false, (271433/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [69, 33], ⟨134, true, (175819/250000)⟩⟩, ⟨.polynomial 64, [84, 81, 5], ⟨48, true, (168577/500000)⟩⟩, ⟨.polynomial 90, [16, 78, 7], ⟨235, true, (78481/200000)⟩⟩, ⟨.polynomial 65, [17, 77, 72], ⟨237, true, (2523/8000)⟩⟩, ⟨.polynomial 66, [18, 42, 72], ⟨239, true, (436629/1000000)⟩⟩, ⟨.polynomial 67, [83, 81, 14], ⟨245, true, (184251/500000)⟩⟩, ⟨.polynomial 68, [82, 45, 19], ⟨258, true, (240641/500000)⟩⟩, ⟨.polynomial 69, [38, 74, 10], ⟨359, true, (99519/250000)⟩⟩]
def state28 : List Endpoint := [⟨359, true, (99519/250000)⟩, ⟨258, true, (240641/500000)⟩, ⟨245, true, (184251/500000)⟩, ⟨239, true, (436629/1000000)⟩, ⟨237, true, (2523/8000)⟩, ⟨235, true, (78481/200000)⟩, ⟨48, true, (168577/500000)⟩, ⟨134, true, (175819/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [78, 76, 25], ⟨139, true, (73819/200000)⟩⟩, ⟨.polynomial 71, [19, 76, 68], ⟨389, true, (92097/250000)⟩⟩, ⟨.polynomial 72, [74, 26, 71], ⟨148, true, (67269/200000)⟩⟩, ⟨.polynomial 74, [73, 14, 71], ⟨569, true, (79519/250000)⟩⟩, ⟨.polynomial 92, [6, 52, 12, 77, 62], ⟨145, true, (64279/500000)⟩⟩, ⟨.polynomial 76, [79, 1, 78, 26, 20], ⟨589, true, (97829/500000)⟩⟩, ⟨.polynomial 16, [13, 77, 5, 1, 60], ⟨149, true, (128757/1000000)⟩⟩, ⟨.polynomial 77, [98, 91, 43, 93, 22], ⟨26, true, (65993/500000)⟩⟩]
def state29 : List Endpoint := [⟨26, true, (65993/500000)⟩, ⟨149, true, (128757/1000000)⟩, ⟨589, true, (97829/500000)⟩, ⟨145, true, (64279/500000)⟩, ⟨569, true, (79519/250000)⟩, ⟨148, true, (67269/200000)⟩, ⟨389, true, (92097/250000)⟩, ⟨139, true, (73819/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 78, [94, 21, 92, 51, 23], ⟨236, true, (26113/200000)⟩⟩, ⟨.polynomial 79, [95, 30, 93, 21, 24], ⟨268, true, (138467/1000000)⟩⟩, ⟨.polynomial 80, [96, 6, 94, 39, 25], ⟨269, true, (108401/500000)⟩⟩, ⟨.polynomial 19, [15, 83, 44, 42, 66], ⟨127, true, (275823/1000000)⟩⟩, ⟨.polynomial 81, [99, 50, 10, 4, 15, 100, 68], ⟨36, true, (130443/1000000)⟩⟩, ⟨.polynomial 93, [20, 96, 85, 18, 44, 15, 48], ⟨347, true, (259253/1000000)⟩⟩, ⟨.polynomial 82, [81, 98, 42, 97, 82, 15, 71], ⟨678, true, (106853/1000000)⟩⟩, ⟨.polynomial 26, [22, 97, 87, 6, 46, 101, 70], ⟨126, true, (25221/100000)⟩⟩]
def state30 : List Endpoint := [⟨126, true, (25221/100000)⟩, ⟨678, true, (106853/1000000)⟩, ⟨347, true, (259253/1000000)⟩, ⟨36, true, (130443/1000000)⟩, ⟨127, true, (275823/1000000)⟩, ⟨269, true, (108401/500000)⟩, ⟨268, true, (138467/1000000)⟩, ⟨236, true, (26113/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 27, [24, 93, 88, 7, 49, 94, 36], ⟨346, true, (42517/200000)⟩⟩, ⟨.polynomial 83, [53, 92, 87, 54, 107, 93, 70], ⟨67, true, (5411/50000)⟩⟩, ⟨.polynomial 94, [104, 93, 100, 50, 51, 94, 79], ⟨467, true, (26137/250000)⟩⟩, ⟨.polynomial 84, [3, 94, 101, 18, 7, 95, 80], ⟨167, true, (55401/500000)⟩⟩, ⟨.polynomial 85, [33, 92, 90, 27, 97, 15, 54], ⟨357, true, (43733/250000)⟩⟩, ⟨.polynomial 86, [92, 7, 20, 37, 21, 93, 75], ⟨479, true, (60479/500000)⟩⟩, ⟨.polynomial 31, [110, 33, 50, 112, 31, 92, 74], ⟨69, true, (272059/1000000)⟩⟩, ⟨.polynomial 87, [25, 91, 107, 1, 109, 34, 38], ⟨279, true, (106477/500000)⟩⟩]
def state31 : List Endpoint := [⟨279, true, (106477/500000)⟩, ⟨69, true, (272059/1000000)⟩, ⟨479, true, (60479/500000)⟩, ⟨357, true, (43733/250000)⟩, ⟨167, true, (55401/500000)⟩, ⟨467, true, (26137/250000)⟩, ⟨67, true, (5411/50000)⟩, ⟨346, true, (42517/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨279, true, (106477/500000)⟩, ⟨69, true, (272059/1000000)⟩, ⟨479, true, (60479/500000)⟩, ⟨357, true, (43733/250000)⟩, ⟨167, true, (55401/500000)⟩, ⟨467, true, (26137/250000)⟩, ⟨67, true, (5411/50000)⟩, ⟨346, true, (42517/200000)⟩, ⟨126, true, (25221/100000)⟩, ⟨678, true, (106853/1000000)⟩, ⟨347, true, (259253/1000000)⟩, ⟨36, true, (130443/1000000)⟩, ⟨127, true, (275823/1000000)⟩, ⟨269, true, (108401/500000)⟩, ⟨268, true, (138467/1000000)⟩, ⟨236, true, (26113/200000)⟩, ⟨149, true, (128757/1000000)⟩, ⟨589, true, (97829/500000)⟩, ⟨145, true, (64279/500000)⟩, ⟨569, true, (79519/250000)⟩, ⟨148, true, (67269/200000)⟩, ⟨389, true, (92097/250000)⟩, ⟨139, true, (73819/200000)⟩, ⟨245, true, (184251/500000)⟩, ⟨48, true, (168577/500000)⟩, ⟨134, true, (175819/250000)⟩, ⟨58, true, (704719/1000000)⟩, ⟨579, true, (33019/250000)⟩, ⟨468, true, (75577/500000)⟩, ⟨356, true, (17003/100000)⟩, ⟨457, false, (100061/500000)⟩, ⟨56, false, (474429/1000000)⟩, ⟨145, false, (148847/500000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 26, 30, 31, 34, 35, 36, 37, 38, 47, 50, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 88, [11, 1, 58], ⟨39, true, (247751/500000)⟩⟩, ⟨.polynomial 38, [73, 7, 53], ⟨56, true, (14711/50000)⟩⟩, ⟨.polynomial 40, [17, 68, 31], ⟨235, true, (78719/200000)⟩⟩, ⟨.polynomial 41, [18, 67, 62], ⟨237, true, (63313/200000)⟩⟩, ⟨.polynomial 89, [19, 17, 62], ⟨239, true, (440367/1000000)⟩⟩, ⟨.polynomial 95, [28, 47, 37], ⟨125, false, (805687/1000000)⟩⟩, ⟨.polynomial 98, [47, 71, 36], ⟨245, false, (56541/100000)⟩⟩, ⟨.polynomial 43, [49, 75, 15], ⟨146, false, (106257/200000)⟩⟩]
def state32 : List Endpoint := [⟨146, false, (106257/200000)⟩, ⟨245, false, (56541/100000)⟩, ⟨125, false, (805687/1000000)⟩, ⟨239, true, (440367/1000000)⟩, ⟨237, true, (63313/200000)⟩, ⟨235, true, (78719/200000)⟩, ⟨56, true, (14711/50000)⟩, ⟨39, true, (247751/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 44, [76, 72, 13], ⟨247, true, (72637/250000)⟩⟩, ⟨.polynomial 45, [74, 9, 36], ⟨259, true, (43803/100000)⟩⟩, ⟨.polynomial 46, [74, 24, 19], ⟨278, true, (4229/12500)⟩⟩, ⟨.polynomial 96, [21, 68, 13], ⟨349, true, (473211/1000000)⟩⟩, ⟨.polynomial 48, [72, 71, 16], ⟨137, true, (148401/500000)⟩⟩, ⟨.polynomial 51, [67, 18, 17], ⟨146, true, (6167/20000)⟩⟩, ⟨.polynomial 97, [19, 16, 64], ⟨469, true, (159253/500000)⟩⟩, ⟨.polynomial 53, [24, 65, 64], ⟨689, true, (292853/1000000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (292853/1000000)⟩, ⟨469, true, (159253/500000)⟩, ⟨146, true, (6167/20000)⟩, ⟨137, true, (148401/500000)⟩, ⟨349, true, (473211/1000000)⟩, ⟨278, true, (4229/12500)⟩, ⟨259, true, (43803/100000)⟩, ⟨247, true, (72637/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [6, 64], ⟨59, true, (17349/100000)⟩⟩, ⟨.polynomial 99, [14, 10], ⟨234, true, (35211/200000)⟩⟩, ⟨.polynomial 57, [0], ⟨123, true, (35211/200000)⟩⟩, ⟨.polynomial 58, [37], ⟨134, false, (435721/500000)⟩⟩, ⟨.polynomial 58, [45], ⟨145, false, (74181/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 50, 19, 32, 92, 43, 74], ⟨169, true, (185679/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 74, 28, 94, 46, 78, 50], ⟨478, true, (152259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [67, 7, 24, 93, 68, 6], ⟨56, false, (472233/1000000)⟩⟩]
def state34 : List Endpoint := [⟨56, false, (472233/1000000)⟩, ⟨478, true, (152259/1000000)⟩, ⟨169, true, (185679/1000000)⟩, ⟨145, false, (74181/250000)⟩, ⟨134, false, (435721/500000)⟩, ⟨123, true, (35211/200000)⟩, ⟨234, true, (35211/200000)⟩, ⟨59, true, (17349/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [68, 8, 25, 94, 50, 41], ⟨568, true, (256219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [67, 79, 37, 16, 67], ⟨127, false, (492947/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [68, 80, 38, 17, 7, 6], ⟨137, false, (18857/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 29, 27, 18, 96, 89, 48], ⟨378, true, (5759/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 12, 41, 42, 51, 84, 83], ⟨456, true, (3701/20000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [67, 78, 29, 18, 52, 85, 84], ⟨457, true, (15279/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 16, 90, 37, 63, 9], ⟨456, false, (271081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 85, 18, 41, 64, 10], ⟨457, false, (199021/1000000)⟩⟩]
def state35 : List Endpoint := [⟨457, false, (199021/1000000)⟩, ⟨456, false, (271081/1000000)⟩, ⟨457, true, (15279/125000)⟩, ⟨456, true, (3701/20000)⟩, ⟨378, true, (5759/31250)⟩, ⟨137, false, (18857/40000)⟩, ⟨127, false, (492947/1000000)⟩, ⟨568, true, (256219/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 36, 91, 92, 93, 35], ⟨356, true, (171417/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 37, 92, 93, 95, 53, 10], ⟨468, true, (30539/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [26, 38, 39, 88, 89, 87, 53], ⟨579, true, (66199/500000)⟩⟩, ⟨.polynomial 60, [87, 44], ⟨58, true, (706703/1000000)⟩⟩, ⟨.polynomial 61, [42, 86], ⟨89, true, (70807/100000)⟩⟩, ⟨.polynomial 0, [101, 41], ⟨124, true, (177663/250000)⟩⟩, ⟨.polynomial 62, [97, 43], ⟨134, true, (352199/500000)⟩⟩, ⟨.polynomial 64, [112, 109, 5], ⟨48, true, (67739/200000)⟩⟩]
def state36 : List Endpoint := [⟨48, true, (67739/200000)⟩, ⟨134, true, (352199/500000)⟩, ⟨124, true, (177663/250000)⟩, ⟨89, true, (70807/100000)⟩, ⟨58, true, (706703/1000000)⟩, ⟨579, true, (66199/500000)⟩, ⟨468, true, (30539/200000)⟩, ⟨356, true, (171417/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨48, true, (67739/200000)⟩, ⟨134, true, (352199/500000)⟩, ⟨124, true, (177663/250000)⟩, ⟨89, true, (70807/100000)⟩, ⟨58, true, (706703/1000000)⟩, ⟨579, true, (66199/500000)⟩, ⟨468, true, (30539/200000)⟩, ⟨356, true, (171417/1000000)⟩, ⟨457, false, (199021/1000000)⟩, ⟨456, false, (271081/1000000)⟩, ⟨457, true, (15279/125000)⟩, ⟨456, true, (3701/20000)⟩, ⟨378, true, (5759/31250)⟩, ⟨127, false, (492947/1000000)⟩, ⟨568, true, (256219/1000000)⟩, ⟨56, false, (472233/1000000)⟩, ⟨478, true, (152259/1000000)⟩, ⟨169, true, (185679/1000000)⟩, ⟨145, false, (74181/250000)⟩, ⟨689, true, (292853/1000000)⟩, ⟨469, true, (159253/500000)⟩, ⟨137, true, (148401/500000)⟩, ⟨349, true, (473211/1000000)⟩, ⟨247, true, (72637/250000)⟩, ⟨146, false, (106257/200000)⟩, ⟨125, false, (805687/1000000)⟩, ⟨239, true, (440367/1000000)⟩, ⟨237, true, (63313/200000)⟩, ⟨56, true, (14711/50000)⟩, ⟨39, true, (247751/500000)⟩, ⟨69, true, (272059/1000000)⟩, ⟨357, true, (43733/250000)⟩, ⟨346, true, (42517/200000)⟩, ⟨268, true, (138467/1000000)⟩, ⟨236, true, (26113/200000)⟩, ⟨149, true, (128757/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 24, 25, 27, 28, 31, 32, 34, 35, 36, 38, 39, 41, 43, 47, 54, 55, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 90, [34, 69, 7], ⟨235, true, (197491/500000)⟩⟩, ⟨.polynomial 67, [72, 70, 12], ⟨245, true, (7421/20000)⟩⟩, ⟨.polynomial 68, [71, 35, 16], ⟨258, true, (243843/500000)⟩⟩, ⟨.polynomial 69, [34, 63, 8], ⟨359, true, (40033/100000)⟩⟩, ⟨.polynomial 70, [67, 65, 21], ⟨139, true, (371679/1000000)⟩⟩, ⟨.polynomial 71, [17, 65, 57], ⟨389, true, (23143/62500)⟩⟩, ⟨.polynomial 72, [63, 22, 60], ⟨148, true, (338259/1000000)⟩⟩, ⟨.polynomial 74, [62, 12, 60], ⟨569, true, (159199/500000)⟩⟩]
def state37 : List Endpoint := [⟨569, true, (159199/500000)⟩, ⟨148, true, (338259/1000000)⟩, ⟨389, true, (23143/62500)⟩, ⟨139, true, (371679/1000000)⟩, ⟨359, true, (40033/100000)⟩, ⟨258, true, (243843/500000)⟩, ⟨245, true, (7421/20000)⟩, ⟨235, true, (197491/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 92, [6, 43, 10, 66, 51], ⟨145, true, (12991/100000)⟩⟩, ⟨.polynomial 76, [68, 1, 67, 23, 18], ⟨589, true, (98567/500000)⟩⟩, ⟨.polynomial 16, [11, 66, 5, 1, 49], ⟨149, true, (32457/250000)⟩⟩, ⟨.polynomial 77, [87, 80, 39, 82, 20], ⟨26, true, (132843/1000000)⟩⟩, ⟨.polynomial 78, [83, 19, 81, 44, 21], ⟨236, true, (131739/1000000)⟩⟩, ⟨.polynomial 79, [84, 27, 82, 19, 22], ⟨268, true, (70143/500000)⟩⟩, ⟨.polynomial 80, [85, 6, 83, 34, 23], ⟨269, true, (218503/1000000)⟩⟩, ⟨.polynomial 19, [42, 72, 38, 36, 55], ⟨127, true, (34721/125000)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (34721/125000)⟩, ⟨269, true, (218503/1000000)⟩, ⟨268, true, (70143/500000)⟩, ⟨236, true, (131739/1000000)⟩, ⟨26, true, (132843/1000000)⟩, ⟨149, true, (32457/250000)⟩, ⟨589, true, (98567/500000)⟩, ⟨145, true, (12991/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 81, [88, 46, 10, 4, 42, 89, 57], ⟨36, true, (131713/1000000)⟩⟩, ⟨.polynomial 93, [18, 85, 74, 16, 38, 15, 42], ⟨347, true, (263589/1000000)⟩⟩, ⟨.polynomial 82, [70, 87, 37, 86, 71, 15, 60], ⟨678, true, (6743/62500)⟩⟩, ⟨.polynomial 26, [20, 86, 76, 6, 40, 90, 59], ⟨126, true, (50601/200000)⟩⟩, ⟨.polynomial 27, [22, 82, 77, 7, 43, 83, 33], ⟨346, true, (213741/1000000)⟩⟩, ⟨.polynomial 83, [49, 81, 76, 50, 96, 82, 59], ⟨67, true, (109023/1000000)⟩⟩, ⟨.polynomial 94, [93, 82, 89, 44, 45, 83, 68], ⟨467, true, (13227/125000)⟩⟩, ⟨.polynomial 84, [3, 83, 90, 18, 7, 84, 69], ⟨167, true, (111459/1000000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (111459/1000000)⟩, ⟨467, true, (13227/125000)⟩, ⟨67, true, (109023/1000000)⟩, ⟨346, true, (213741/1000000)⟩, ⟨126, true, (50601/200000)⟩, ⟨678, true, (6743/62500)⟩, ⟨347, true, (263589/1000000)⟩, ⟨36, true, (131713/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 85, [31, 81, 79, 25, 86, 15, 48], ⟨357, true, (176049/1000000)⟩⟩, ⟨.polynomial 86, [81, 7, 20, 35, 21, 82, 64], ⟨479, true, (122277/1000000)⟩⟩, ⟨.polynomial 31, [99, 31, 45, 101, 29, 81, 63], ⟨69, true, (273097/1000000)⟩⟩, ⟨.polynomial 87, [25, 80, 96, 1, 98, 32, 36], ⟨279, true, (53667/250000)⟩⟩, ⟨.polynomial 36, [11, 6, 90], ⟨37, true, (41717/125000)⟩⟩, ⟨.polynomial 88, [12, 2, 90], ⟨39, true, (49781/100000)⟩⟩, ⟨.polynomial 38, [105, 8, 85], ⟨56, true, (295023/1000000)⟩⟩, ⟨.polynomial 40, [18, 100, 38], ⟨235, true, (99039/250000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (99039/250000)⟩, ⟨56, true, (295023/1000000)⟩, ⟨39, true, (49781/100000)⟩, ⟨37, true, (41717/125000)⟩, ⟨279, true, (53667/250000)⟩, ⟨69, true, (273097/1000000)⟩, ⟨479, true, (122277/1000000)⟩, ⟨357, true, (176049/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [19, 99, 94], ⟨237, true, (317739/1000000)⟩⟩, ⟨.polynomial 89, [20, 18, 94], ⟨239, true, (221621/500000)⟩⟩, ⟨.polynomial 95, [32, 79, 52], ⟨125, false, (802169/1000000)⟩⟩, ⟨.polynomial 98, [79, 103, 43], ⟨245, false, (564309/1000000)⟩⟩, ⟨.polynomial 43, [81, 107, 16], ⟨146, false, (53049/100000)⟩⟩, ⟨.polynomial 44, [108, 104, 14], ⟨247, true, (36477/125000)⟩⟩, ⟨.polynomial 45, [106, 10, 43], ⟨259, true, (220033/500000)⟩⟩, ⟨.polynomial 96, [21, 99, 13], ⟨349, true, (239433/500000)⟩⟩]
def state41 : List Endpoint := [⟨349, true, (239433/500000)⟩, ⟨259, true, (220033/500000)⟩, ⟨247, true, (36477/125000)⟩, ⟨146, false, (53049/100000)⟩, ⟨245, false, (564309/1000000)⟩, ⟨125, false, (802169/1000000)⟩, ⟨239, true, (221621/500000)⟩, ⟨237, true, (317739/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨349, true, (239433/500000)⟩, ⟨259, true, (220033/500000)⟩, ⟨247, true, (36477/125000)⟩, ⟨146, false, (53049/100000)⟩, ⟨245, false, (564309/1000000)⟩, ⟨125, false, (802169/1000000)⟩, ⟨239, true, (221621/500000)⟩, ⟨237, true, (317739/1000000)⟩, ⟨235, true, (99039/250000)⟩, ⟨56, true, (295023/1000000)⟩, ⟨39, true, (49781/100000)⟩, ⟨37, true, (41717/125000)⟩, ⟨279, true, (53667/250000)⟩, ⟨69, true, (273097/1000000)⟩, ⟨479, true, (122277/1000000)⟩, ⟨357, true, (176049/1000000)⟩, ⟨167, true, (111459/1000000)⟩, ⟨467, true, (13227/125000)⟩, ⟨67, true, (109023/1000000)⟩, ⟨346, true, (213741/1000000)⟩, ⟨678, true, (6743/62500)⟩, ⟨347, true, (263589/1000000)⟩, ⟨36, true, (131713/1000000)⟩, ⟨127, true, (34721/125000)⟩, ⟨269, true, (218503/1000000)⟩, ⟨268, true, (70143/500000)⟩, ⟨236, true, (131739/1000000)⟩, ⟨149, true, (32457/250000)⟩, ⟨589, true, (98567/500000)⟩, ⟨145, true, (12991/100000)⟩, ⟨569, true, (159199/500000)⟩, ⟨148, true, (338259/1000000)⟩, ⟨389, true, (23143/62500)⟩, ⟨139, true, (371679/1000000)⟩, ⟨245, true, (7421/20000)⟩, ⟨48, true, (67739/200000)⟩, ⟨134, true, (352199/500000)⟩, ⟨58, true, (706703/1000000)⟩, ⟨468, true, (30539/200000)⟩, ⟨356, true, (171417/1000000)⟩, ⟨56, false, (472233/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 38, 40, 41, 44, 46, 47, 55, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [68, 67, 16], ⟨137, true, (297459/1000000)⟩⟩, ⟨.polynomial 51, [63, 18, 17], ⟨146, true, (12411/40000)⟩⟩, ⟨.polynomial 97, [19, 16, 60], ⟨469, true, (321093/1000000)⟩⟩, ⟨.polynomial 53, [23, 61, 60], ⟨689, true, (4592/15625)⟩⟩, ⟨.polynomial 54, [5, 60], ⟨59, true, (21787/125000)⟩⟩, ⟨.polynomial 99, [13, 9], ⟨234, true, (177627/1000000)⟩⟩, ⟨.polynomial 57, [0], ⟨123, true, (177627/1000000)⟩⟩, ⟨.polynomial 58, [36], ⟨134, false, (87009/100000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (87009/100000)⟩, ⟨123, true, (177627/1000000)⟩, ⟨234, true, (177627/1000000)⟩, ⟨59, true, (21787/125000)⟩, ⟨689, true, (4592/15625)⟩, ⟨469, true, (321093/1000000)⟩, ⟨146, true, (12411/40000)⟩, ⟨137, true, (297459/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [44], ⟨145, false, (147801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 48, 18, 31, 88, 42, 70], ⟨169, true, (186801/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 25, 90, 21, 89, 43, 71], ⟨179, true, (122569/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 71, 29, 91, 46, 75, 49], ⟨478, true, (76571/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [64, 8, 25, 90, 65, 7], ⟨56, false, (471113/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [65, 9, 26, 91, 50, 41], ⟨568, true, (257873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 76, 37, 16, 64], ⟨127, false, (491679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 77, 38, 17, 8, 7], ⟨137, false, (469239/1000000)⟩⟩]
def state43 : List Endpoint := [⟨137, false, (469239/1000000)⟩, ⟨127, false, (491679/1000000)⟩, ⟨568, true, (257873/1000000)⟩, ⟨56, false, (471113/1000000)⟩, ⟨478, true, (76571/500000)⟩, ⟨179, true, (122569/1000000)⟩, ⟨169, true, (186801/1000000)⟩, ⟨145, false, (147801/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 30, 28, 18, 93, 86, 48], ⟨378, true, (185319/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 13, 41, 42, 51, 81, 80], ⟨456, true, (18623/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 16, 86, 37, 59, 9], ⟨456, false, (270739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 81, 18, 40, 60, 10], ⟨457, false, (99119/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 36, 87, 88, 89, 35], ⟨356, true, (172437/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 37, 88, 89, 91, 52, 9], ⟨468, true, (19191/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 38, 39, 84, 85, 83, 52], ⟨579, true, (66257/500000)⟩⟩, ⟨.polynomial 60, [83, 43], ⟨58, true, (353869/500000)⟩⟩]
def state44 : List Endpoint := [⟨58, true, (353869/500000)⟩, ⟨579, true, (66257/500000)⟩, ⟨468, true, (19191/125000)⟩, ⟨356, true, (172437/1000000)⟩, ⟨457, false, (99119/500000)⟩, ⟨456, false, (270739/1000000)⟩, ⟨456, true, (18623/100000)⟩, ⟨378, true, (185319/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [42, 82], ⟨89, true, (708873/1000000)⟩⟩, ⟨.polynomial 0, [97, 41], ⟨124, true, (711309/1000000)⟩⟩, ⟨.polynomial 62, [93, 43], ⟨134, true, (352833/500000)⟩⟩, ⟨.polynomial 64, [108, 105, 5], ⟨48, true, (42441/125000)⟩⟩, ⟨.polynomial 90, [54, 102, 7], ⟨235, true, (49647/125000)⟩⟩, ⟨.polynomial 67, [105, 103, 11], ⟨245, true, (37223/100000)⟩⟩, ⟨.polynomial 68, [104, 55, 16], ⟨258, true, (491159/1000000)⟩⟩, ⟨.polynomial 100, [104, 43, 8], ⟨259, true, (220091/500000)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (220091/500000)⟩, ⟨258, true, (491159/1000000)⟩, ⟨245, true, (37223/100000)⟩, ⟨235, true, (49647/125000)⟩, ⟨48, true, (42441/125000)⟩, ⟨134, true, (352833/500000)⟩, ⟨124, true, (711309/1000000)⟩, ⟨89, true, (708873/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨259, true, (220091/500000)⟩, ⟨258, true, (491159/1000000)⟩, ⟨245, true, (37223/100000)⟩, ⟨235, true, (49647/125000)⟩, ⟨48, true, (42441/125000)⟩, ⟨134, true, (352833/500000)⟩, ⟨124, true, (711309/1000000)⟩, ⟨89, true, (708873/1000000)⟩, ⟨58, true, (353869/500000)⟩, ⟨579, true, (66257/500000)⟩, ⟨468, true, (19191/125000)⟩, ⟨356, true, (172437/1000000)⟩, ⟨457, false, (99119/500000)⟩, ⟨456, false, (270739/1000000)⟩, ⟨378, true, (185319/1000000)⟩, ⟨127, false, (491679/1000000)⟩, ⟨568, true, (257873/1000000)⟩, ⟨56, false, (471113/1000000)⟩, ⟨478, true, (76571/500000)⟩, ⟨179, true, (122569/1000000)⟩, ⟨169, true, (186801/1000000)⟩, ⟨145, false, (147801/500000)⟩, ⟨689, true, (4592/15625)⟩, ⟨469, true, (321093/1000000)⟩, ⟨137, true, (297459/1000000)⟩, ⟨349, true, (239433/500000)⟩, ⟨247, true, (36477/125000)⟩, ⟨146, false, (53049/100000)⟩, ⟨125, false, (802169/1000000)⟩, ⟨239, true, (221621/500000)⟩, ⟨237, true, (317739/1000000)⟩, ⟨56, true, (295023/1000000)⟩, ⟨39, true, (49781/100000)⟩, ⟨69, true, (273097/1000000)⟩, ⟨357, true, (176049/1000000)⟩, ⟨346, true, (213741/1000000)⟩, ⟨149, true, (32457/250000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 28, 29, 31, 32, 34, 35, 37, 38, 39, 41, 42, 45, 47, 51, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [34, 61, 9], ⟨359, true, (401563/1000000)⟩⟩, ⟨.polynomial 70, [65, 63, 21], ⟨139, true, (372801/1000000)⟩⟩, ⟨.polynomial 71, [16, 63, 55], ⟨389, true, (371319/1000000)⟩⟩, ⟨.polynomial 72, [61, 21, 58], ⟨148, true, (169571/500000)⟩⟩, ⟨.polynomial 74, [60, 13, 58], ⟨569, true, (159257/500000)⟩⟩, ⟨.polynomial 92, [7, 41, 11, 64, 49], ⟨145, true, (8163/62500)⟩⟩, ⟨.polynomial 16, [11, 63, 4, 0, 46], ⟨149, true, (65213/500000)⟩⟩, ⟨.polynomial 77, [84, 77, 38, 79, 20], ⟨26, true, (133287/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (133287/1000000)⟩, ⟨149, true, (65213/500000)⟩, ⟨145, true, (8163/62500)⟩, ⟨569, true, (159257/500000)⟩, ⟨148, true, (169571/500000)⟩, ⟨389, true, (371319/1000000)⟩, ⟨139, true, (372801/1000000)⟩, ⟨359, true, (401563/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 78, [80, 19, 78, 43, 21], ⟨236, true, (132653/1000000)⟩⟩, ⟨.polynomial 79, [81, 25, 79, 19, 22], ⟨268, true, (141317/1000000)⟩⟩, ⟨.polynomial 80, [82, 5, 80, 33, 23], ⟨269, true, (219707/1000000)⟩⟩, ⟨.polynomial 19, [41, 69, 37, 35, 52], ⟨127, true, (55879/200000)⟩⟩, ⟨.polynomial 81, [85, 45, 9, 4, 41, 86, 54], ⟨36, true, (16559/125000)⟩⟩, ⟨.polynomial 93, [18, 82, 71, 16, 37, 15, 41], ⟨347, true, (8309/31250)⟩⟩, ⟨.polynomial 101, [72, 14, 33, 16, 7, 83, 42], ⟨479, true, (123029/1000000)⟩⟩, ⟨.polynomial 82, [68, 85, 37, 84, 69, 16, 58], ⟨678, true, (21689/200000)⟩⟩]
def state47 : List Endpoint := [⟨678, true, (21689/200000)⟩, ⟨479, true, (123029/1000000)⟩, ⟨347, true, (8309/31250)⟩, ⟨36, true, (16559/125000)⟩, ⟨127, true, (55879/200000)⟩, ⟨269, true, (219707/1000000)⟩, ⟨268, true, (141317/1000000)⟩, ⟨236, true, (132653/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 26, [21, 84, 74, 7, 40, 88, 57], ⟨126, true, (253639/1000000)⟩⟩, ⟨.polynomial 27, [23, 80, 75, 8, 43, 81, 32], ⟨346, true, (214829/1000000)⟩⟩, ⟨.polynomial 83, [49, 79, 74, 50, 94, 80, 57], ⟨67, true, (109407/1000000)⟩⟩, ⟨.polynomial 102, [50, 16, 93, 18, 27, 81, 69], ⟨568, true, (25883/100000)⟩⟩, ⟨.polynomial 94, [92, 81, 88, 45, 46, 82, 67], ⟨467, true, (106671/1000000)⟩⟩, ⟨.polynomial 84, [4, 82, 89, 19, 9, 83, 68], ⟨167, true, (111877/1000000)⟩⟩, ⟨.polynomial 85, [33, 80, 78, 27, 85, 16, 49], ⟨357, true, (44209/250000)⟩⟩, ⟨.polynomial 31, [97, 32, 45, 99, 30, 79, 61], ⟨69, true, (8549/31250)⟩⟩]
def state48 : List Endpoint := [⟨69, true, (8549/31250)⟩, ⟨357, true, (44209/250000)⟩, ⟨167, true, (111877/1000000)⟩, ⟨467, true, (106671/1000000)⟩, ⟨568, true, (25883/100000)⟩, ⟨67, true, (109407/1000000)⟩, ⟨346, true, (214829/1000000)⟩, ⟨126, true, (253639/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 87, [26, 78, 94, 9, 96, 33, 37], ⟨279, true, (107821/500000)⟩⟩, ⟨.polynomial 36, [12, 6, 88], ⟨37, true, (334879/1000000)⟩⟩, ⟨.polynomial 88, [13, 2, 88], ⟨39, true, (3119/6250)⟩⟩, ⟨.polynomial 38, [103, 8, 83], ⟨56, true, (295407/1000000)⟩⟩, ⟨.polynomial 40, [19, 98, 39], ⟨235, true, (39809/100000)⟩⟩, ⟨.polynomial 41, [20, 97, 92], ⟨237, true, (318653/1000000)⟩⟩, ⟨.polynomial 89, [21, 19, 92], ⟨239, true, (5567/12500)⟩⟩, ⟨.polynomial 95, [33, 77, 52], ⟨125, false, (799867/1000000)⟩⟩]
def state49 : List Endpoint := [⟨125, false, (799867/1000000)⟩, ⟨239, true, (5567/12500)⟩, ⟨237, true, (318653/1000000)⟩, ⟨235, true, (39809/100000)⟩, ⟨56, true, (295407/1000000)⟩, ⟨39, true, (3119/6250)⟩, ⟨37, true, (334879/1000000)⟩, ⟨279, true, (107821/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 98, [77, 101, 44], ⟨245, false, (281763/500000)⟩⟩, ⟨.polynomial 43, [79, 105, 16], ⟨146, false, (8279/15625)⟩⟩, ⟨.polynomial 44, [106, 102, 13], ⟨247, true, (292671/1000000)⟩⟩, ⟨.polynomial 103, [105, 25, 15], ⟨258, true, (493147/1000000)⟩⟩, ⟨.polynomial 45, [105, 11, 45], ⟨259, true, (110289/250000)⟩⟩, ⟨.polynomial 96, [23, 98, 22], ⟨349, true, (481917/1000000)⟩⟩, ⟨.polynomial 48, [102, 101, 16], ⟨137, true, (297877/1000000)⟩⟩, ⟨.polynomial 51, [97, 18, 17], ⟨146, true, (77887/250000)⟩⟩]
def state50 : List Endpoint := [⟨146, true, (77887/250000)⟩, ⟨137, true, (297877/1000000)⟩, ⟨349, true, (481917/1000000)⟩, ⟨259, true, (110289/250000)⟩, ⟨258, true, (493147/1000000)⟩, ⟨247, true, (292671/1000000)⟩, ⟨146, false, (8279/15625)⟩, ⟨245, false, (281763/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨146, true, (77887/250000)⟩, ⟨137, true, (297877/1000000)⟩, ⟨349, true, (481917/1000000)⟩, ⟨259, true, (110289/250000)⟩, ⟨258, true, (493147/1000000)⟩, ⟨247, true, (292671/1000000)⟩, ⟨146, false, (8279/15625)⟩, ⟨245, false, (281763/500000)⟩, ⟨125, false, (799867/1000000)⟩, ⟨239, true, (5567/12500)⟩, ⟨237, true, (318653/1000000)⟩, ⟨235, true, (39809/100000)⟩, ⟨56, true, (295407/1000000)⟩, ⟨39, true, (3119/6250)⟩, ⟨37, true, (334879/1000000)⟩, ⟨279, true, (107821/500000)⟩, ⟨69, true, (8549/31250)⟩, ⟨357, true, (44209/250000)⟩, ⟨167, true, (111877/1000000)⟩, ⟨467, true, (106671/1000000)⟩, ⟨568, true, (25883/100000)⟩, ⟨67, true, (109407/1000000)⟩, ⟨346, true, (214829/1000000)⟩, ⟨678, true, (21689/200000)⟩, ⟨479, true, (123029/1000000)⟩, ⟨347, true, (8309/31250)⟩, ⟨36, true, (16559/125000)⟩, ⟨127, true, (55879/200000)⟩, ⟨269, true, (219707/1000000)⟩, ⟨268, true, (141317/1000000)⟩, ⟨236, true, (132653/1000000)⟩, ⟨149, true, (65213/500000)⟩, ⟨145, true, (8163/62500)⟩, ⟨569, true, (159257/500000)⟩, ⟨148, true, (169571/500000)⟩, ⟨389, true, (371319/1000000)⟩, ⟨139, true, (372801/1000000)⟩, ⟨245, true, (37223/100000)⟩, ⟨48, true, (42441/125000)⟩, ⟨134, true, (352833/500000)⟩, ⟨468, true, (19191/125000)⟩, ⟨356, true, (172437/1000000)⟩, ⟨56, false, (471113/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 42, 44, 45, 50, 51, 57, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 97, [19, 24, 60], ⟨469, true, (3227/10000)⟩⟩, ⟨.polynomial 53, [24, 61, 60], ⟨689, true, (58889/200000)⟩⟩, ⟨.polynomial 54, [5, 60], ⟨59, true, (21841/125000)⟩⟩, ⟨.polynomial 99, [14, 10], ⟨234, true, (178799/1000000)⟩⟩, ⟨.polynomial 57, [0], ⟨123, true, (178799/1000000)⟩⟩, ⟨.polynomial 58, [37], ⟨134, false, (54337/62500)⟩⟩, ⟨.polynomial 58, [45], ⟨145, false, (147167/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 48, 19, 33, 88, 43, 70], ⟨169, true, (93651/500000)⟩⟩]
def state51 : List Endpoint := [⟨169, true, (93651/500000)⟩, ⟨145, false, (147167/500000)⟩, ⟨134, false, (54337/62500)⟩, ⟨123, true, (178799/1000000)⟩, ⟨234, true, (178799/1000000)⟩, ⟨59, true, (21841/125000)⟩, ⟨689, true, (58889/200000)⟩, ⟨469, true, (3227/10000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 25, 90, 22, 89, 44, 71], ⟨179, true, (1917/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 71, 30, 91, 47, 75, 49], ⟨478, true, (76807/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [64, 8, 26, 90, 65, 7], ⟨56, false, (47051/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [63, 75, 38, 16, 63], ⟨127, false, (61353/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [64, 76, 39, 17, 7, 6], ⟨137, false, (3743/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 37, 28, 18, 92, 85, 48], ⟨378, true, (185933/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 12, 42, 43, 51, 80, 79], ⟨456, true, (186803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 15, 85, 37, 58, 8], ⟨456, false, (54077/200000)⟩⟩]
def state52 : List Endpoint := [⟨456, false, (54077/200000)⟩, ⟨456, true, (186803/1000000)⟩, ⟨378, true, (185933/1000000)⟩, ⟨137, false, (3743/8000)⟩, ⟨127, false, (61353/125000)⟩, ⟨56, false, (47051/100000)⟩, ⟨478, true, (76807/500000)⟩, ⟨179, true, (1917/15625)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 80, 17, 41, 59, 9], ⟨457, false, (197589/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 35, 86, 87, 88, 34], ⟨356, true, (21637/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 36, 87, 88, 90, 52, 8], ⟨468, true, (76987/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 37, 38, 83, 84, 82, 52], ⟨579, true, (66291/500000)⟩⟩, ⟨.polynomial 60, [82, 43], ⟨58, true, (141659/200000)⟩⟩, ⟨.polynomial 61, [42, 81], ⟨89, true, (709257/1000000)⟩⟩, ⟨.polynomial 0, [96, 40], ⟨124, true, (711727/1000000)⟩⟩, ⟨.polynomial 62, [92, 42], ⟨134, true, (706521/1000000)⟩⟩]
def state53 : List Endpoint := [⟨134, true, (706521/1000000)⟩, ⟨124, true, (711727/1000000)⟩, ⟨89, true, (709257/1000000)⟩, ⟨58, true, (141659/200000)⟩, ⟨579, true, (66291/500000)⟩, ⟨468, true, (76987/500000)⟩, ⟨356, true, (21637/125000)⟩, ⟨457, false, (197589/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [107, 104, 5], ⟨48, true, (169987/500000)⟩⟩, ⟨.polynomial 90, [55, 101, 7], ⟨235, true, (398749/1000000)⟩⟩, ⟨.polynomial 67, [104, 102, 11], ⟨245, true, (372803/1000000)⟩⟩, ⟨.polynomial 100, [102, 42, 7], ⟨259, true, (55153/125000)⟩⟩, ⟨.polynomial 69, [45, 95, 8], ⟨359, true, (201209/500000)⟩⟩, ⟨.polynomial 70, [99, 97, 21], ⟨139, true, (186651/500000)⟩⟩, ⟨.polynomial 71, [16, 97, 89], ⟨389, true, (371933/1000000)⟩⟩, ⟨.polynomial 72, [95, 21, 92], ⟨148, true, (169807/500000)⟩⟩]
def state54 : List Endpoint := [⟨148, true, (169807/500000)⟩, ⟨389, true, (371933/1000000)⟩, ⟨139, true, (186651/500000)⟩, ⟨359, true, (201209/500000)⟩, ⟨259, true, (55153/125000)⟩, ⟨245, true, (372803/1000000)⟩, ⟨235, true, (398749/1000000)⟩, ⟨48, true, (169987/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨148, true, (169807/500000)⟩, ⟨389, true, (371933/1000000)⟩, ⟨139, true, (186651/500000)⟩, ⟨359, true, (201209/500000)⟩, ⟨259, true, (55153/125000)⟩, ⟨245, true, (372803/1000000)⟩, ⟨235, true, (398749/1000000)⟩, ⟨48, true, (169987/500000)⟩, ⟨134, true, (706521/1000000)⟩, ⟨124, true, (711727/1000000)⟩, ⟨89, true, (709257/1000000)⟩, ⟨58, true, (141659/200000)⟩, ⟨579, true, (66291/500000)⟩, ⟨468, true, (76987/500000)⟩, ⟨356, true, (21637/125000)⟩, ⟨457, false, (197589/1000000)⟩, ⟨456, false, (54077/200000)⟩, ⟨127, false, (61353/125000)⟩, ⟨56, false, (47051/100000)⟩, ⟨179, true, (1917/15625)⟩, ⟨145, false, (147167/500000)⟩, ⟨689, true, (58889/200000)⟩, ⟨469, true, (3227/10000)⟩, ⟨137, true, (297877/1000000)⟩, ⟨349, true, (481917/1000000)⟩, ⟨258, true, (493147/1000000)⟩, ⟨247, true, (292671/1000000)⟩, ⟨146, false, (8279/15625)⟩, ⟨125, false, (799867/1000000)⟩, ⟨239, true, (5567/12500)⟩, ⟨237, true, (318653/1000000)⟩, ⟨56, true, (295407/1000000)⟩, ⟨39, true, (3119/6250)⟩, ⟨69, true, (8549/31250)⟩, ⟨568, true, (25883/100000)⟩, ⟨346, true, (214829/1000000)⟩, ⟨149, true, (65213/500000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 25, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 48, 52, 54, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 74, [56, 12, 54], ⟨569, true, (159291/500000)⟩⟩, ⟨.polynomial 92, [6, 37, 10, 60, 45], ⟨145, true, (8187/62500)⟩⟩, ⟨.polynomial 16, [10, 59, 4, 0, 42], ⟨149, true, (26151/200000)⟩⟩, ⟨.polynomial 77, [80, 73, 34, 75, 19], ⟨26, true, (66797/500000)⟩⟩, ⟨.polynomial 78, [76, 18, 74, 39, 20], ⟨236, true, (33357/250000)⟩⟩, ⟨.polynomial 79, [77, 39, 75, 18, 21], ⟨268, true, (28397/200000)⟩⟩, ⟨.polynomial 80, [78, 5, 76, 28, 22], ⟨269, true, (220571/1000000)⟩⟩, ⟨.polynomial 19, [37, 65, 33, 30, 48], ⟨127, true, (280503/1000000)⟩⟩]
def state55 : List Endpoint := [⟨127, true, (280503/1000000)⟩, ⟨269, true, (220571/1000000)⟩, ⟨268, true, (28397/200000)⟩, ⟨236, true, (33357/250000)⟩, ⟨26, true, (66797/500000)⟩, ⟨149, true, (26151/200000)⟩, ⟨145, true, (8187/62500)⟩, ⟨569, true, (159291/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 81, [81, 41, 9, 4, 37, 82, 50], ⟨36, true, (132971/1000000)⟩⟩, ⟨.polynomial 93, [17, 78, 67, 15, 32, 14, 37], ⟨347, true, (267343/1000000)⟩⟩, ⟨.polynomial 101, [68, 14, 29, 15, 7, 79, 38], ⟨479, true, (61843/500000)⟩⟩, ⟨.polynomial 82, [64, 81, 32, 80, 65, 36, 54], ⟨678, true, (2719/25000)⟩⟩, ⟨.polynomial 26, [20, 80, 70, 7, 35, 84, 53], ⟨126, true, (254097/1000000)⟩⟩, ⟨.polynomial 27, [22, 76, 71, 8, 39, 77, 30], ⟨346, true, (26949/125000)⟩⟩, ⟨.polynomial 83, [45, 75, 70, 46, 90, 76, 53], ⟨67, true, (54803/500000)⟩⟩, ⟨.polynomial 102, [46, 16, 89, 18, 26, 77, 65], ⟨568, true, (32423/125000)⟩⟩]
def state56 : List Endpoint := [⟨568, true, (32423/125000)⟩, ⟨67, true, (54803/500000)⟩, ⟨346, true, (26949/125000)⟩, ⟨126, true, (254097/1000000)⟩, ⟨678, true, (2719/25000)⟩, ⟨479, true, (61843/500000)⟩, ⟨347, true, (267343/1000000)⟩, ⟨36, true, (132971/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 94, [88, 77, 84, 40, 42, 78, 63], ⟨467, true, (53577/500000)⟩⟩, ⟨.polynomial 84, [4, 78, 85, 19, 9, 79, 64], ⟨167, true, (112133/1000000)⟩⟩, ⟨.polynomial 85, [32, 76, 74, 26, 81, 16, 45], ⟨357, true, (177381/1000000)⟩⟩, ⟨.polynomial 31, [93, 31, 40, 95, 29, 75, 57], ⟨69, true, (273811/1000000)⟩⟩, ⟨.polynomial 87, [25, 74, 90, 9, 92, 32, 36], ⟨279, true, (216371/1000000)⟩⟩, ⟨.polynomial 36, [12, 6, 84], ⟨37, true, (335577/1000000)⟩⟩, ⟨.polynomial 88, [13, 2, 84], ⟨39, true, (249891/500000)⟩⟩, ⟨.polynomial 38, [99, 8, 79], ⟨56, true, (147803/500000)⟩⟩]
def state57 : List Endpoint := [⟨56, true, (147803/500000)⟩, ⟨39, true, (249891/500000)⟩, ⟨37, true, (335577/1000000)⟩, ⟨279, true, (216371/1000000)⟩, ⟨69, true, (273811/1000000)⟩, ⟨357, true, (177381/1000000)⟩, ⟨167, true, (112133/1000000)⟩, ⟨467, true, (53577/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 40, [19, 94, 38], ⟨235, true, (99881/250000)⟩⟩, ⟨.polynomial 41, [20, 93, 88], ⟨237, true, (79857/250000)⟩⟩, ⟨.polynomial 89, [21, 19, 88], ⟨239, true, (446999/1000000)⟩⟩, ⟨.polynomial 95, [32, 73, 47], ⟨125, false, (399013/500000)⟩⟩, ⟨.polynomial 98, [73, 97, 43], ⟨245, false, (562877/1000000)⟩⟩, ⟨.polynomial 43, [75, 101, 16], ⟨146, false, (264699/500000)⟩⟩, ⟨.polynomial 44, [102, 98, 13], ⟨247, true, (146577/500000)⟩⟩, ⟨.polynomial 103, [101, 25, 15], ⟨258, true, (494369/1000000)⟩⟩]
def state58 : List Endpoint := [⟨258, true, (494369/1000000)⟩, ⟨247, true, (146577/500000)⟩, ⟨146, false, (264699/500000)⟩, ⟨245, false, (562877/1000000)⟩, ⟨125, false, (399013/500000)⟩, ⟨239, true, (446999/1000000)⟩, ⟨237, true, (79857/250000)⟩, ⟨235, true, (99881/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 45, [101, 11, 44], ⟨259, true, (441953/1000000)⟩⟩, ⟨.polynomial 96, [23, 94, 22], ⟨349, true, (484029/1000000)⟩⟩, ⟨.polynomial 48, [98, 97, 16], ⟨137, true, (298133/1000000)⟩⟩, ⟨.polynomial 51, [93, 18, 17], ⟨146, true, (312287/1000000)⟩⟩, ⟨.polynomial 97, [19, 25, 90], ⟨469, true, (1012/3125)⟩⟩, ⟨.polynomial 53, [25, 91, 90], ⟨689, true, (7369/25000)⟩⟩, ⟨.polynomial 54, [5, 90], ⟨59, true, (175043/1000000)⟩⟩, ⟨.polynomial 99, [14, 10], ⟨234, true, (179697/1000000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (179697/1000000)⟩, ⟨59, true, (175043/1000000)⟩, ⟨689, true, (7369/25000)⟩, ⟨469, true, (1012/3125)⟩, ⟨146, true, (312287/1000000)⟩, ⟨137, true, (298133/1000000)⟩, ⟨349, true, (484029/1000000)⟩, ⟨259, true, (441953/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨234, true, (179697/1000000)⟩, ⟨59, true, (175043/1000000)⟩, ⟨689, true, (7369/25000)⟩, ⟨469, true, (1012/3125)⟩, ⟨146, true, (312287/1000000)⟩, ⟨137, true, (298133/1000000)⟩, ⟨349, true, (484029/1000000)⟩, ⟨258, true, (494369/1000000)⟩, ⟨247, true, (146577/500000)⟩, ⟨146, false, (264699/500000)⟩, ⟨125, false, (399013/500000)⟩, ⟨239, true, (446999/1000000)⟩, ⟨237, true, (79857/250000)⟩, ⟨56, true, (147803/500000)⟩, ⟨39, true, (249891/500000)⟩, ⟨37, true, (335577/1000000)⟩, ⟨279, true, (216371/1000000)⟩, ⟨69, true, (273811/1000000)⟩, ⟨357, true, (177381/1000000)⟩, ⟨167, true, (112133/1000000)⟩, ⟨467, true, (53577/500000)⟩, ⟨568, true, (32423/125000)⟩, ⟨67, true, (54803/500000)⟩, ⟨346, true, (26949/125000)⟩, ⟨678, true, (2719/25000)⟩, ⟨479, true, (61843/500000)⟩, ⟨347, true, (267343/1000000)⟩, ⟨36, true, (132971/1000000)⟩, ⟨127, true, (280503/1000000)⟩, ⟨269, true, (220571/1000000)⟩, ⟨268, true, (28397/200000)⟩, ⟨236, true, (33357/250000)⟩, ⟨149, true, (26151/200000)⟩, ⟨145, true, (8187/62500)⟩, ⟨569, true, (159291/500000)⟩, ⟨148, true, (169807/500000)⟩, ⟨389, true, (371933/1000000)⟩, ⟨139, true, (186651/500000)⟩, ⟨245, true, (372803/1000000)⟩, ⟨48, true, (169987/500000)⟩, ⟨134, true, (706521/1000000)⟩, ⟨468, true, (76987/500000)⟩, ⟨356, true, (21637/125000)⟩, ⟨56, false, (47051/100000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 45, 47, 48, 53, 54, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [0], ⟨123, true, (179697/1000000)⟩⟩, ⟨.polynomial 58, [34], ⟨134, false, (54313/62500)⟩⟩, ⟨.polynomial 58, [42], ⟨145, false, (293479/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 45, 16, 30, 84, 40, 66], ⟨169, true, (93767/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 22, 86, 19, 85, 41, 67], ⟨179, true, (122741/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 67, 27, 87, 44, 71, 46], ⟨478, true, (38467/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [61, 8, 23, 86, 62, 7], ⟨56, false, (235081/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [60, 71, 35, 15, 60], ⟨127, false, (490341/1000000)⟩⟩]
def state60 : List Endpoint := [⟨127, false, (490341/1000000)⟩, ⟨56, false, (235081/500000)⟩, ⟨478, true, (38467/250000)⟩, ⟨179, true, (122741/1000000)⟩, ⟨169, true, (93767/500000)⟩, ⟨145, false, (293479/1000000)⟩, ⟨134, false, (54313/62500)⟩, ⟨123, true, (179697/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [61, 72, 36, 16, 7, 6], ⟨137, false, (233543/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 34, 25, 17, 88, 81, 45], ⟨378, true, (46573/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 12, 39, 40, 48, 76, 75], ⟨456, true, (23387/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 15, 81, 34, 55, 8], ⟨456, false, (135073/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [10, 76, 17, 38, 56, 9], ⟨457, false, (12323/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 32, 82, 83, 84, 31], ⟨356, true, (173497/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 33, 83, 84, 86, 49, 8], ⟨468, true, (154221/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [24, 34, 35, 79, 80, 78, 49], ⟨579, true, (33157/250000)⟩⟩]
def state61 : List Endpoint := [⟨579, true, (33157/250000)⟩, ⟨468, true, (154221/1000000)⟩, ⟨356, true, (173497/1000000)⟩, ⟨457, false, (12323/62500)⟩, ⟨456, false, (135073/500000)⟩, ⟨456, true, (23387/125000)⟩, ⟨378, true, (46573/250000)⟩, ⟨137, false, (233543/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 60, [78, 40], ⟨58, true, (70861/100000)⟩⟩, ⟨.polynomial 61, [39, 77], ⟨89, true, (44341/62500)⟩⟩, ⟨.polynomial 0, [92, 37], ⟨124, true, (711983/1000000)⟩⟩, ⟨.polynomial 62, [88, 39], ⟨134, true, (176751/250000)⟩⟩, ⟨.polynomial 64, [103, 100, 5], ⟨48, true, (340221/1000000)⟩⟩, ⟨.polynomial 90, [52, 97, 7], ⟨235, true, (15997/40000)⟩⟩, ⟨.polynomial 67, [100, 98, 11], ⟨245, true, (46637/125000)⟩⟩, ⟨.polynomial 100, [98, 39, 7], ⟨259, true, (441999/1000000)⟩⟩]
def state62 : List Endpoint := [⟨259, true, (441999/1000000)⟩, ⟨245, true, (46637/125000)⟩, ⟨235, true, (15997/40000)⟩, ⟨48, true, (340221/1000000)⟩, ⟨134, true, (176751/250000)⟩, ⟨124, true, (711983/1000000)⟩, ⟨89, true, (44341/62500)⟩, ⟨58, true, (70861/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨259, true, (441999/1000000)⟩, ⟨245, true, (46637/125000)⟩, ⟨235, true, (15997/40000)⟩, ⟨48, true, (340221/1000000)⟩, ⟨134, true, (176751/250000)⟩, ⟨124, true, (711983/1000000)⟩, ⟨89, true, (44341/62500)⟩, ⟨58, true, (70861/100000)⟩, ⟨579, true, (33157/250000)⟩, ⟨468, true, (154221/1000000)⟩, ⟨356, true, (173497/1000000)⟩, ⟨457, false, (12323/62500)⟩, ⟨456, false, (135073/500000)⟩, ⟨378, true, (46573/250000)⟩, ⟨127, false, (490341/1000000)⟩, ⟨56, false, (235081/500000)⟩, ⟨478, true, (38467/250000)⟩, ⟨179, true, (122741/1000000)⟩, ⟨169, true, (93767/500000)⟩, ⟨145, false, (293479/1000000)⟩, ⟨689, true, (7369/25000)⟩, ⟨469, true, (1012/3125)⟩, ⟨137, true, (298133/1000000)⟩, ⟨349, true, (484029/1000000)⟩, ⟨258, true, (494369/1000000)⟩, ⟨247, true, (146577/500000)⟩, ⟨146, false, (264699/500000)⟩, ⟨125, false, (399013/500000)⟩, ⟨239, true, (446999/1000000)⟩, ⟨237, true, (79857/250000)⟩, ⟨56, true, (147803/500000)⟩, ⟨39, true, (249891/500000)⟩, ⟨69, true, (273811/1000000)⟩, ⟨357, true, (177381/1000000)⟩, ⟨568, true, (32423/125000)⟩, ⟨346, true, (26949/125000)⟩, ⟨149, true, (26151/200000)⟩, ⟨345, false, (153/500)⟩, ⟨578, false, (12157262717/31500500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 45, 47, 56, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 69, [33, 58, 8], ⟨359, true, (403009/1000000)⟩⟩, ⟨.polynomial 70, [62, 60, 19], ⟨139, true, (186767/500000)⟩⟩, ⟨.polynomial 71, [15, 60, 52], ⟨389, true, (93073/250000)⟩⟩, ⟨.polynomial 72, [58, 19, 55], ⟨148, true, (84967/250000)⟩⟩, ⟨.polynomial 74, [57, 12, 55], ⟨569, true, (79657/250000)⟩⟩, ⟨.polynomial 92, [6, 41, 10, 61, 49], ⟨145, true, (65601/500000)⟩⟩, ⟨.polynomial 16, [10, 60, 4, 0, 46], ⟨149, true, (13093/100000)⟩⟩, ⟨.polynomial 77, [81, 74, 37, 76, 19], ⟨26, true, (6689/50000)⟩⟩]
def state63 : List Endpoint := [⟨26, true, (6689/50000)⟩, ⟨149, true, (13093/100000)⟩, ⟨145, true, (65601/500000)⟩, ⟨569, true, (79657/250000)⟩, ⟨148, true, (84967/250000)⟩, ⟨389, true, (93073/250000)⟩, ⟨139, true, (186767/500000)⟩, ⟨359, true, (403009/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 78, [77, 18, 75, 43, 20], ⟨236, true, (133947/1000000)⟩⟩, ⟨.polynomial 79, [78, 43, 76, 18, 21], ⟨268, true, (71193/500000)⟩⟩, ⟨.polynomial 80, [79, 5, 77, 31, 22], ⟨269, true, (110587/500000)⟩⟩, ⟨.polynomial 19, [40, 66, 36, 33, 52], ⟨127, true, (140601/500000)⟩⟩, ⟨.polynomial 81, [82, 44, 9, 4, 40, 83, 54], ⟨36, true, (16663/125000)⟩⟩, ⟨.polynomial 93, [17, 79, 68, 15, 35, 14, 40], ⟨347, true, (268383/1000000)⟩⟩, ⟨.polynomial 101, [69, 14, 31, 15, 7, 80, 41], ⟨479, true, (15519/125000)⟩⟩, ⟨.polynomial 82, [65, 82, 35, 81, 66, 39, 58], ⟨678, true, (108949/1000000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (108949/1000000)⟩, ⟨479, true, (15519/125000)⟩, ⟨347, true, (268383/1000000)⟩, ⟨36, true, (16663/125000)⟩, ⟨127, true, (140601/500000)⟩, ⟨269, true, (110587/500000)⟩, ⟨268, true, (71193/500000)⟩, ⟨236, true, (133947/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 26, [20, 81, 71, 7, 38, 85, 57], ⟨126, true, (127189/500000)⟩⟩, ⟨.polynomial 27, [22, 77, 72, 8, 42, 78, 31], ⟨346, true, (216043/1000000)⟩⟩, ⟨.polynomial 83, [48, 76, 71, 49, 91, 77, 57], ⟨67, true, (54861/500000)⟩⟩, ⟨.polynomial 102, [49, 16, 90, 18, 26, 78, 67], ⟨568, true, (129853/500000)⟩⟩, ⟨.polynomial 94, [89, 78, 85, 43, 45, 79, 67], ⟨467, true, (53737/500000)⟩⟩, ⟨.polynomial 84, [4, 79, 86, 19, 9, 80, 68], ⟨167, true, (56141/500000)⟩⟩, ⟨.polynomial 85, [32, 77, 75, 26, 82, 16, 48], ⟨357, true, (177727/1000000)⟩⟩, ⟨.polynomial 31, [94, 31, 43, 96, 29, 76, 61], ⟨69, true, (136973/500000)⟩⟩]
def state65 : List Endpoint := [⟨69, true, (136973/500000)⟩, ⟨357, true, (177727/1000000)⟩, ⟨167, true, (56141/500000)⟩, ⟨467, true, (53737/500000)⟩, ⟨568, true, (129853/500000)⟩, ⟨67, true, (54861/500000)⟩, ⟨346, true, (216043/1000000)⟩, ⟨126, true, (127189/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨69, true, (136973/500000)⟩, ⟨357, true, (177727/1000000)⟩, ⟨167, true, (56141/500000)⟩, ⟨467, true, (53737/500000)⟩, ⟨568, true, (129853/500000)⟩, ⟨67, true, (54861/500000)⟩, ⟨346, true, (216043/1000000)⟩, ⟨126, true, (127189/500000)⟩, ⟨678, true, (108949/1000000)⟩, ⟨479, true, (15519/125000)⟩, ⟨347, true, (268383/1000000)⟩, ⟨36, true, (16663/125000)⟩, ⟨127, true, (140601/500000)⟩, ⟨269, true, (110587/500000)⟩, ⟨268, true, (71193/500000)⟩, ⟨236, true, (133947/1000000)⟩, ⟨149, true, (13093/100000)⟩, ⟨145, true, (65601/500000)⟩, ⟨569, true, (79657/250000)⟩, ⟨148, true, (84967/250000)⟩, ⟨389, true, (93073/250000)⟩, ⟨139, true, (186767/500000)⟩, ⟨245, true, (46637/125000)⟩, ⟨48, true, (340221/1000000)⟩, ⟨134, true, (176751/250000)⟩, ⟨579, true, (33157/250000)⟩, ⟨468, true, (154221/1000000)⟩, ⟨356, true, (173497/1000000)⟩, ⟨457, false, (12323/62500)⟩, ⟨456, false, (135073/500000)⟩, ⟨56, false, (235081/500000)⟩, ⟨145, false, (293479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 39, 43, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 87, [22, 44, 59, 9, 61, 25, 29], ⟨279, true, (5421/25000)⟩⟩, ⟨.polynomial 36, [12, 6, 53], ⟨37, true, (168013/500000)⟩⟩, ⟨.polynomial 88, [13, 2, 53], ⟨39, true, (2001/4000)⟩⟩, ⟨.polynomial 38, [68, 8, 48], ⟨56, true, (147861/500000)⟩⟩, ⟨.polynomial 40, [19, 63, 31], ⟨235, true, (100111/250000)⟩⟩, ⟨.polynomial 41, [20, 62, 57], ⟨237, true, (319947/1000000)⟩⟩, ⟨.polynomial 89, [21, 19, 57], ⟨239, true, (448121/1000000)⟩⟩, ⟨.polynomial 95, [29, 47, 38], ⟨125, false, (398439/500000)⟩⟩]
def state66 : List Endpoint := [⟨125, false, (398439/500000)⟩, ⟨239, true, (448121/1000000)⟩, ⟨237, true, (319947/1000000)⟩, ⟨235, true, (100111/250000)⟩, ⟨56, true, (147861/500000)⟩, ⟨39, true, (2001/4000)⟩, ⟨37, true, (168013/500000)⟩, ⟨279, true, (5421/25000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 98, [47, 66, 36], ⟨245, false, (70307/125000)⟩⟩, ⟨.polynomial 43, [49, 70, 16], ⟨146, false, (529117/1000000)⟩⟩, ⟨.polynomial 44, [71, 67, 13], ⟨247, true, (146737/500000)⟩⟩, ⟨.polynomial 103, [70, 25, 15], ⟨258, true, (123773/250000)⟩⟩, ⟨.polynomial 96, [22, 62, 21], ⟨349, true, (97107/200000)⟩⟩, ⟨.polynomial 48, [66, 65, 15], ⟨137, true, (149141/500000)⟩⟩, ⟨.polynomial 51, [61, 17, 16], ⟨146, true, (78189/250000)⟩⟩, ⟨.polynomial 97, [18, 24, 59], ⟨469, true, (162313/500000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (162313/500000)⟩, ⟨146, true, (78189/250000)⟩, ⟨137, true, (149141/500000)⟩, ⟨349, true, (97107/200000)⟩, ⟨258, true, (123773/250000)⟩, ⟨247, true, (146737/500000)⟩, ⟨146, false, (529117/1000000)⟩, ⟨245, false, (70307/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 53, [24, 60, 59], ⟨689, true, (294949/1000000)⟩⟩, ⟨.polynomial 99, [12, 8], ⟨234, true, (7211/40000)⟩⟩, ⟨.polynomial 57, [0], ⟨123, true, (7211/40000)⟩⟩, ⟨.polynomial 58, [36], ⟨134, false, (434399/500000)⟩⟩, ⟨.polynomial 58, [44], ⟨145, false, (73249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 48, 17, 32, 85, 42, 67], ⟨169, true, (187649/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 23, 87, 20, 86, 43, 68], ⟨179, true, (24553/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 68, 28, 88, 46, 72, 49], ⟨478, true, (154011/1000000)⟩⟩]
def state68 : List Endpoint := [⟨478, true, (154011/1000000)⟩, ⟨179, true, (24553/200000)⟩, ⟨169, true, (187649/1000000)⟩, ⟨145, false, (73249/250000)⟩, ⟨134, false, (434399/500000)⟩, ⟨123, true, (7211/40000)⟩, ⟨234, true, (7211/40000)⟩, ⟨689, true, (294949/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 71, 36, 13, 64], ⟨127, false, (490021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 72, 37, 14, 6, 5], ⟨137, false, (46659/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 35, 25, 15, 88, 81, 46], ⟨378, true, (93257/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 10, 40, 41, 49, 76, 75], ⟨456, true, (37451/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 13, 81, 34, 60, 7], ⟨456, false, (270011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 76, 15, 39, 61, 8], ⟨457, false, (7877/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 32, 82, 83, 84, 31], ⟨356, true, (173751/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 33, 83, 84, 86, 50, 7], ⟨468, true, (30873/200000)⟩⟩]
def state69 : List Endpoint := [⟨468, true, (30873/200000)⟩, ⟨356, true, (173751/1000000)⟩, ⟨457, false, (7877/40000)⟩, ⟨456, false, (270011/1000000)⟩, ⟨456, true, (37451/200000)⟩, ⟨378, true, (93257/500000)⟩, ⟨137, false, (46659/100000)⟩, ⟨127, false, (490021/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨468, true, (30873/200000)⟩, ⟨356, true, (173751/1000000)⟩, ⟨457, false, (7877/40000)⟩, ⟨456, false, (270011/1000000)⟩, ⟨456, true, (37451/200000)⟩, ⟨378, true, (93257/500000)⟩, ⟨127, false, (490021/1000000)⟩, ⟨179, true, (24553/200000)⟩, ⟨169, true, (187649/1000000)⟩, ⟨145, false, (73249/250000)⟩, ⟨689, true, (294949/1000000)⟩, ⟨469, true, (162313/500000)⟩, ⟨137, true, (149141/500000)⟩, ⟨349, true, (97107/200000)⟩, ⟨258, true, (123773/250000)⟩, ⟨247, true, (146737/500000)⟩, ⟨146, false, (529117/1000000)⟩, ⟨125, false, (398439/500000)⟩, ⟨239, true, (448121/1000000)⟩, ⟨237, true, (319947/1000000)⟩, ⟨56, true, (147861/500000)⟩, ⟨39, true, (2001/4000)⟩, ⟨279, true, (5421/25000)⟩, ⟨69, true, (136973/500000)⟩, ⟨167, true, (56141/500000)⟩, ⟨467, true, (53737/500000)⟩, ⟨568, true, (129853/500000)⟩, ⟨346, true, (216043/1000000)⟩, ⟨236, true, (133947/1000000)⟩, ⟨149, true, (13093/100000)⟩, ⟨569, true, (79657/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (1049460721/2520040000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 28, 29, 31, 32, 34, 35, 36, 38, 47, 48, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [16, 24, 25, 46, 47, 45, 30], ⟨579, true, (132657/1000000)⟩⟩, ⟨.polynomial 0, [57, 25], ⟨124, true, (178033/250000)⟩⟩, ⟨.polynomial 62, [53, 27], ⟨134, true, (176831/250000)⟩⟩, ⟨.polynomial 90, [31, 61, 4], ⟨235, true, (200349/500000)⟩⟩, ⟨.polynomial 67, [64, 62, 8], ⟨245, true, (74651/200000)⟩⟩, ⟨.polynomial 100, [62, 27, 4], ⟨259, true, (442497/1000000)⟩⟩, ⟨.polynomial 70, [58, 56, 14], ⟨139, true, (373649/1000000)⟩⟩, ⟨.polynomial 71, [12, 56, 49], ⟨389, true, (186257/500000)⟩⟩]
def state70 : List Endpoint := [⟨389, true, (186257/500000)⟩, ⟨139, true, (373649/1000000)⟩, ⟨259, true, (442497/1000000)⟩, ⟨245, true, (74651/200000)⟩, ⟨235, true, (200349/500000)⟩, ⟨134, true, (176831/250000)⟩, ⟨124, true, (178033/250000)⟩, ⟨579, true, (132657/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 74, [52, 7, 51], ⟨569, true, (318657/1000000)⟩⟩, ⟨.polynomial 92, [4, 38, 7, 56, 46], ⟨145, true, (32829/250000)⟩⟩, ⟨.polynomial 16, [7, 55, 3, 0, 43], ⟨149, true, (13103/100000)⟩⟩, ⟨.polynomial 77, [76, 69, 31, 71, 14], ⟨26, true, (133887/1000000)⟩⟩, ⟨.polynomial 78, [72, 13, 70, 39, 15], ⟨236, true, (8391/62500)⟩⟩, ⟨.polynomial 79, [73, 39, 71, 13, 16], ⟨268, true, (71309/500000)⟩⟩, ⟨.polynomial 80, [74, 5, 72, 25, 17], ⟨269, true, (110783/500000)⟩⟩, ⟨.polynomial 19, [34, 61, 30, 27, 49], ⟨127, true, (70413/250000)⟩⟩]
def state71 : List Endpoint := [⟨127, true, (70413/250000)⟩, ⟨269, true, (110783/500000)⟩, ⟨268, true, (71309/500000)⟩, ⟨236, true, (8391/62500)⟩, ⟨26, true, (133887/1000000)⟩, ⟨149, true, (13103/100000)⟩, ⟨145, true, (32829/250000)⟩, ⟨569, true, (318657/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 81, [77, 39, 8, 4, 34, 78, 51], ⟨36, true, (133517/1000000)⟩⟩, ⟨.polynomial 93, [14, 74, 63, 13, 29, 12, 34], ⟨347, true, (134513/500000)⟩⟩, ⟨.polynomial 101, [64, 12, 25, 13, 7, 75, 35], ⟨479, true, (31109/250000)⟩⟩, ⟨.polynomial 82, [61, 77, 29, 76, 62, 33, 55], ⟨678, true, (54531/500000)⟩⟩, ⟨.polynomial 26, [17, 76, 66, 7, 32, 80, 54], ⟨126, true, (254551/1000000)⟩⟩, ⟨.polynomial 27, [19, 72, 67, 8, 36, 73, 27], ⟨346, true, (216331/1000000)⟩⟩, ⟨.polynomial 83, [42, 71, 66, 43, 86, 72, 54], ⟨67, true, (21959/200000)⟩⟩, ⟨.polynomial 94, [83, 72, 79, 36, 38, 73, 63], ⟨467, true, (1077/10000)⟩⟩]
def state72 : List Endpoint := [⟨467, true, (1077/10000)⟩, ⟨67, true, (21959/200000)⟩, ⟨346, true, (216331/1000000)⟩, ⟨126, true, (254551/1000000)⟩, ⟨678, true, (54531/500000)⟩, ⟨479, true, (31109/250000)⟩, ⟨347, true, (134513/500000)⟩, ⟨36, true, (133517/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨467, true, (1077/10000)⟩, ⟨67, true, (21959/200000)⟩, ⟨346, true, (216331/1000000)⟩, ⟨126, true, (254551/1000000)⟩, ⟨678, true, (54531/500000)⟩, ⟨479, true, (31109/250000)⟩, ⟨347, true, (134513/500000)⟩, ⟨36, true, (133517/1000000)⟩, ⟨127, true, (70413/250000)⟩, ⟨269, true, (110783/500000)⟩, ⟨268, true, (71309/500000)⟩, ⟨236, true, (8391/62500)⟩, ⟨149, true, (13103/100000)⟩, ⟨145, true, (32829/250000)⟩, ⟨569, true, (318657/1000000)⟩, ⟨389, true, (186257/500000)⟩, ⟨139, true, (373649/1000000)⟩, ⟨245, true, (74651/200000)⟩, ⟨134, true, (176831/250000)⟩, ⟨579, true, (132657/1000000)⟩, ⟨356, true, (173751/1000000)⟩, ⟨457, false, (7877/40000)⟩, ⟨456, false, (270011/1000000)⟩, ⟨145, false, (73249/250000)⟩, ⟨146, false, (529117/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (230060490086171/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 23, 25, 26, 27, 33, 40, 55, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 84, [3, 40, 47, 16, 8, 41, 31], ⟨167, true, (112373/1000000)⟩⟩, ⟨.polynomial 85, [21, 38, 36, 19, 43, 14, 25], ⟨357, true, (88971/500000)⟩⟩, ⟨.polynomial 87, [19, 36, 51, 7, 53, 21, 24], ⟨279, true, (217111/1000000)⟩⟩, ⟨.polynomial 36, [10, 4, 45], ⟨37, true, (42039/125000)⟩⟩, ⟨.polynomial 38, [58, 5, 39], ⟨56, true, (59159/200000)⟩⟩, ⟨.polynomial 40, [16, 54, 25], ⟨235, true, (401007/1000000)⟩⟩, ⟨.polynomial 95, [23, 36, 29], ⟨125, false, (199059/250000)⟩⟩, ⟨.polynomial 98, [36, 55, 28], ⟨245, false, (562213/1000000)⟩⟩]
def state73 : List Endpoint := [⟨245, false, (562213/1000000)⟩, ⟨125, false, (199059/250000)⟩, ⟨235, true, (401007/1000000)⟩, ⟨56, true, (59159/200000)⟩, ⟨37, true, (42039/125000)⟩, ⟨279, true, (217111/1000000)⟩, ⟨357, true, (88971/500000)⟩, ⟨167, true, (112373/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 43, [38, 59, 11], ⟨146, false, (33059/62500)⟩⟩, ⟨.polynomial 44, [60, 56, 9], ⟨247, true, (2937/10000)⟩⟩, ⟨.polynomial 96, [16, 50, 15], ⟨349, true, (243231/500000)⟩⟩, ⟨.polynomial 48, [54, 53, 10], ⟨137, true, (298373/1000000)⟩⟩, ⟨.polynomial 51, [49, 12, 11], ⟨146, true, (313073/1000000)⟩⟩, ⟨.polynomial 97, [13, 18, 47], ⟨469, true, (20321/62500)⟩⟩, ⟨.polynomial 53, [18, 48, 47], ⟨689, true, (147531/500000)⟩⟩, ⟨.polynomial 99, [9, 7], ⟨234, true, (11289/62500)⟩⟩]
def state74 : List Endpoint := [⟨234, true, (11289/62500)⟩, ⟨689, true, (147531/500000)⟩, ⟨469, true, (20321/62500)⟩, ⟨146, true, (313073/1000000)⟩, ⟨137, true, (298373/1000000)⟩, ⟨349, true, (243231/500000)⟩, ⟨247, true, (2937/10000)⟩, ⟨146, false, (33059/62500)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 57, [0], ⟨123, true, (11289/62500)⟩⟩, ⟨.polynomial 58, [30], ⟨134, false, (217171/250000)⟩⟩, ⟨.polynomial 58, [36], ⟨145, false, (73169/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 39, 14, 26, 72, 35, 55], ⟨169, true, (2933/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 18, 74, 16, 73, 36, 56], ⟨179, true, (61389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [51, 58, 29, 11, 4, 3], ⟨137, false, (93253/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [50, 27, 19, 12, 74, 67, 37], ⟨378, true, (9333/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 8, 32, 33, 40, 62, 61], ⟨456, true, (11709/62500)⟩⟩]
def state75 : List Endpoint := [⟨456, true, (11709/62500)⟩, ⟨378, true, (9333/50000)⟩, ⟨137, false, (93253/200000)⟩, ⟨179, true, (61389/500000)⟩, ⟨169, true, (2933/15625)⟩, ⟨145, false, (73169/250000)⟩, ⟨134, false, (217171/250000)⟩, ⟨123, true, (11289/62500)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨456, true, (11709/62500)⟩, ⟨378, true, (9333/50000)⟩, ⟨137, false, (93253/200000)⟩, ⟨179, true, (61389/500000)⟩, ⟨169, true, (2933/15625)⟩, ⟨145, false, (73169/250000)⟩, ⟨134, false, (217171/250000)⟩, ⟨469, true, (20321/62500)⟩, ⟨146, true, (313073/1000000)⟩, ⟨137, true, (298373/1000000)⟩, ⟨349, true, (243231/500000)⟩, ⟨247, true, (2937/10000)⟩, ⟨146, false, (33059/62500)⟩, ⟨125, false, (199059/250000)⟩, ⟨279, true, (217111/1000000)⟩, ⟨357, true, (88971/500000)⟩, ⟨167, true, (112373/1000000)⟩, ⟨467, true, (1077/10000)⟩, ⟨67, true, (21959/200000)⟩, ⟨346, true, (216331/1000000)⟩, ⟨678, true, (54531/500000)⟩, ⟨236, true, (8391/62500)⟩, ⟨149, true, (13103/100000)⟩, ⟨569, true, (318657/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 25, 26, 28, 35, 36, 38, 49, 50, 52, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 8, 37, 19, 24, 5], ⟨456, false, (134961/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 17, 37, 38, 39, 16], ⟨356, true, (34783/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 18, 19, 34, 35, 33, 25], ⟨579, true, (5307/40000)⟩⟩, ⟨.polynomial 60, [33, 23], ⟨58, true, (44307/62500)⟩⟩, ⟨.polynomial 61, [22, 33], ⟨89, true, (141929/200000)⟩⟩, ⟨.polynomial 0, [46, 21], ⟨124, true, (712223/1000000)⟩⟩, ⟨.polynomial 62, [42, 23], ⟨134, true, (14151/20000)⟩⟩, ⟨.polynomial 90, [28, 50, 5], ⟨235, true, (401171/1000000)⟩⟩]
def state76 : List Endpoint := [⟨235, true, (401171/1000000)⟩, ⟨134, true, (14151/20000)⟩, ⟨124, true, (712223/1000000)⟩, ⟨89, true, (141929/200000)⟩, ⟨58, true, (44307/62500)⟩, ⟨579, true, (5307/40000)⟩, ⟨356, true, (34783/200000)⟩, ⟨456, false, (134961/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 67, [53, 51, 8], ⟨245, true, (11667/31250)⟩⟩, ⟨.polynomial 100, [51, 23, 6], ⟨259, true, (221393/500000)⟩⟩, ⟨.polynomial 70, [47, 45, 14], ⟨139, true, (23357/62500)⟩⟩, ⟨.polynomial 71, [12, 45, 39], ⟨389, true, (18633/50000)⟩⟩, ⟨.polynomial 74, [42, 9, 41], ⟨569, true, (12747/40000)⟩⟩, ⟨.polynomial 92, [4, 35, 7, 46, 39], ⟨145, true, (65691/500000)⟩⟩, ⟨.polynomial 16, [7, 45, 3, 0, 39], ⟨149, true, (131091/1000000)⟩⟩, ⟨.polynomial 78, [60, 13, 58, 34, 14], ⟨236, true, (16807/125000)⟩⟩]
def state77 : List Endpoint := [⟨236, true, (16807/125000)⟩, ⟨149, true, (131091/1000000)⟩, ⟨145, true, (65691/500000)⟩, ⟨569, true, (12747/40000)⟩, ⟨389, true, (18633/50000)⟩, ⟨139, true, (23357/62500)⟩, ⟨259, true, (221393/500000)⟩, ⟨245, true, (11667/31250)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 80, [61, 3, 59, 23, 15], ⟨269, true, (221821/1000000)⟩⟩, ⟨.polynomial 93, [10, 59, 49, 9, 26, 8, 30], ⟨347, true, (269401/1000000)⟩⟩, ⟨.polynomial 101, [50, 8, 21, 9, 3, 60, 31], ⟨479, true, (124597/1000000)⟩⟩, ⟨.polynomial 94, [64, 53, 60, 29, 30, 54, 46], ⟨467, true, (53921/500000)⟩⟩, ⟨.polynomial 87, [11, 49, 63, 1, 65, 17, 19], ⟨279, true, (108637/500000)⟩⟩, ⟨.polynomial 89, [5, 4, 56], ⟨239, true, (449277/1000000)⟩⟩, ⟨.polynomial 44, [67, 63, 2], ⟨247, true, (146921/500000)⟩⟩, ⟨.polynomial 45, [65, 2, 20], ⟨259, true, (442949/1000000)⟩⟩]
def state78 : List Endpoint := [⟨259, true, (442949/1000000)⟩, ⟨247, true, (146921/500000)⟩, ⟨239, true, (449277/1000000)⟩, ⟨279, true, (108637/500000)⟩, ⟨467, true, (53921/500000)⟩, ⟨479, true, (124597/1000000)⟩, ⟨347, true, (269401/1000000)⟩, ⟨269, true, (221821/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨259, true, (442949/1000000)⟩, ⟨247, true, (146921/500000)⟩, ⟨239, true, (449277/1000000)⟩, ⟨279, true, (108637/500000)⟩, ⟨479, true, (124597/1000000)⟩, ⟨347, true, (269401/1000000)⟩, ⟨389, true, (18633/50000)⟩, ⟨134, true, (14151/20000)⟩, ⟨124, true, (712223/1000000)⟩, ⟨89, true, (141929/200000)⟩, ⟨58, true, (44307/62500)⟩, ⟨249, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 5, 6, 12, 17, 18, 19, 20, 50, 52, 59, 63, 64, 65, 66, 68, 70] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [11, 4, 3, 1, 19, 14, 6], ⟨378, true, (37351/200000)⟩⟩]
def state79 : List Endpoint := [⟨378, true, (37351/200000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-44307/62500),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-141929/200000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-449277/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-712223/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-442949/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-14151/20000),[])]
def factor7 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-269401/1000000),[])]
def factor8 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-146921/500000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor16 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-18633/50000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-37351/200000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (2,4,5,7) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 9]), (-1,[1, 9]), (-1,[8])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (3,8,9,6) [7] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[6, 13]), (1,[7, 12]), (-1,[2, 7]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (44307/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((44307/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (141929/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((141929/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (449277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((449277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (712223/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((712223/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (442949/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((442949/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (14151/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((14151/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (269401/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((269401/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (146921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((146921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (18633/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((18633/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (37351/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((37351/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(83571/200000)), ((31/251),(415237/1000000)), ((83969/125000),(220/251)), ((623517/1000000),(220/251)), ((83969/125000),(220/251)), ((623517/1000000),(220/251)), ((359759/1000000),(669927/1000000)), ((43301/200000),(491859/1000000)), ((1023537/2000000),(159109/250000)), ((302713/500000),(73887/100000)), ((839043/1000000),1), ((31/251),(93611/250000)), ((31/251),(2607/6250)), ((210067/250000),1)]

def box0 : Box := [((31/251),(418203/1000000)), ((31/251),(213609/500000)), ((588367/1000000),(220/251)), ((589353/1000000),(220/251)), ((588367/1000000),(220/251)), ((589699/1000000),(220/251)), ((344221/1000000),(137531/200000)), ((43301/200000),(134121/250000)), ((1023537/2000000),(683693/1000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(102083/250000)), ((31/251),(216773/500000)), ((16663/20000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(102083/250000)⟩, ⟨1,0,false,(418203/1000000)⟩, ⟨1,13,true,(16663/20000)⟩, ⟨2,1,false,(213609/500000)⟩, ⟨3,12,false,(433677/1000000)⟩, ⟨4,5,true,(589699/1000000)⟩, ⟨5,12,false,(216773/500000)⟩, ⟨6,3,true,(589353/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(418203/1000000)), ((31/251),(213609/500000)), ((662659/1000000),(220/251)), ((589353/1000000),(220/251)), ((662659/1000000),(220/251)), ((589699/1000000),(220/251)), ((174747/500000),(343797/500000)), ((43301/200000),(134121/250000)), ((1023537/2000000),(26921/40000)), ((298157/500000),(754117/1000000)), ((163501/200000),1), ((31/251),(102083/250000)), ((31/251),(216773/500000)), ((16663/20000),1)]
def cutGroup1 : List Cut := [⟨7,8,false,(339767/500000)⟩, ⟨8,6,true,(174747/500000)⟩, ⟨9,6,false,(343797/500000)⟩, ⟨10,9,false,(754117/1000000)⟩, ⟨11,9,true,(298157/500000)⟩, ⟨12,4,true,(662659/1000000)⟩, ⟨12,8,false,(26921/40000)⟩, ⟨13,2,true,(662659/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(52257/125000)), ((31/251),(52019/125000)), ((662659/1000000),(220/251)), ((124309/200000),(220/251)), ((662659/1000000),(220/251)), ((297567/500000),(220/251)), ((174747/500000),(343797/500000)), ((43301/200000),(253553/500000)), ((1023537/2000000),(26921/40000)), ((298157/500000),(754117/1000000)), ((832381/1000000),1), ((31/251),(941/2500)), ((31/251),(216579/500000)), ((16663/20000),1)]
def cutGroup2 : List Cut := [⟨14,7,false,(253553/500000)⟩, ⟨0,11,false,(941/2500)⟩, ⟨1,0,false,(52257/125000)⟩, ⟨15,1,false,(52019/125000)⟩, ⟨3,12,false,(216579/500000)⟩, ⟨4,5,true,(297567/500000)⟩, ⟨16,10,true,(832381/1000000)⟩, ⟨6,3,true,(124309/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(52257/125000)), ((31/251),(52019/125000)), ((662659/1000000),(220/251)), ((124309/200000),(220/251)), ((41739/62500),(220/251)), ((124309/200000),(220/251)), ((179149/500000),(68751/100000)), ((43301/200000),(253553/500000)), ((1023537/2000000),(81371/125000)), ((24203/40000),(187363/250000)), ((52187/62500),1), ((31/251),(941/2500)), ((31/251),(216579/500000)), ((16663/20000),1)]
def cutGroup3 : List Cut := [⟨17,10,true,(52187/62500)⟩, ⟨8,6,true,(179149/500000)⟩, ⟨9,6,false,(68751/100000)⟩, ⟨10,8,false,(81371/125000)⟩, ⟨10,9,false,(187363/250000)⟩, ⟨11,9,true,(24203/40000)⟩, ⟨12,4,true,(41739/62500)⟩, ⟨18,5,true,(124309/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(83571/200000)), ((31/251),(415237/1000000)), ((41739/62500),(220/251)), ((124309/200000),(220/251)), ((41739/62500),(220/251)), ((124309/200000),(220/251)), ((179149/500000),(3357/5000)), ((43301/200000),(502441/1000000)), ((1023537/2000000),(647313/1000000)), ((24203/40000),(187363/250000)), ((52187/62500),1), ((31/251),(93611/250000)), ((31/251),(2607/6250)), ((16663/20000),1)]
def cutGroup4 : List Cut := [⟨13,2,true,(41739/62500)⟩, ⟨14,7,false,(502441/1000000)⟩, ⟨19,8,false,(647313/1000000)⟩, ⟨20,6,false,(3357/5000)⟩, ⟨0,11,false,(93611/250000)⟩, ⟨1,0,false,(83571/200000)⟩, ⟨15,1,false,(415237/1000000)⟩, ⟨3,12,false,(2607/6250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(83571/200000)), ((31/251),(415237/1000000)), ((41739/62500),(220/251)), ((623517/1000000),(220/251)), ((41739/62500),(220/251)), ((124309/200000),(220/251)), ((359759/1000000),(3357/5000)), ((43301/200000),(502441/1000000)), ((1023537/2000000),(159109/250000)), ((302713/500000),(73887/100000)), ((839043/1000000),1), ((31/251),(93611/250000)), ((31/251),(2607/6250)), ((210067/250000),1)]
def cutGroup5 : List Cut := [⟨16,10,true,(836667/1000000)⟩, ⟨6,3,true,(623517/1000000)⟩, ⟨17,10,true,(839043/1000000)⟩, ⟨8,6,true,(359759/1000000)⟩, ⟨10,8,false,(159109/250000)⟩, ⟨10,9,false,(73887/100000)⟩, ⟨10,13,true,(210067/250000)⟩, ⟨11,9,true,(302713/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨12,4,true,(83969/125000)⟩, ⟨18,5,true,(623517/1000000)⟩, ⟨13,2,true,(83969/125000)⟩, ⟨14,7,false,(491859/1000000)⟩, ⟨20,6,false,(669927/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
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
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1312979733361/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-679692441919/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-6539439520583/62750000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-359193033813/2000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-164551781181/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-25538139/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2071992511587/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-124633722899/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12471369359123/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-173756533/1000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((135867156707/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-148284467863/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1399535499609/62750000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-86149055731/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-32888417263/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((1773896848857/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((16774747532777/31375000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨179, false, (61788363127/250000000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨457, false, (75899677753/400000000000)⟩, ⟨389, false, (4184918561809/7843750000000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (183092213/502000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51630959097/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (16774747532777/31375000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (16961658157777/31375000000000)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨24, false, (30536604396923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (907372939/6250000000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11037500001/50000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (31988292651/200000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (679692441919/2000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (15463780809/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (61788363127/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((61788363127/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,8) true (5802580931/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((5802580931/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (75899677753/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((75899677753/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (4184918561809/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((4184918561809/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (151218730717/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((151218730717/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (925666838569/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((925666838569/1568750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (183092213/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((183092213/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (258892909/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((258892909/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51630959097/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51630959097/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (203574481373121/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((203574481373121/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (16774747532777/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((16774747532777/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (16961658157777/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((16961658157777/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (322785067/393756250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((322785067/393756250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (30520372796923/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((30520372796923/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (30536604396923/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((30536604396923/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,8,9) false (907372939/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-907372939/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (11037500001/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11037500001/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (124633722899/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-124633722899/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (31988292651/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-31988292651/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (679692441919/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-679692441919/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (15463780809/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-15463780809/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 9 2 1 6 7
def clause : Clause := [[(-1,[126, 379]), (1,[167, 239]), (-1,[267, 139]), (-1,[127, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 3 6 2 4 5 7
def clause : Clause := [[(-1,[245, 367]), (-1,[457, 236]), (-1,[257, 346]), (1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by simpa [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 29], ⟨67, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [88, 79, 62], ⟨25, true, (154363/500000)⟩⟩, ⟨.polynomial 2, [22, 76, 30], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [19, 67, 41], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [19, 69, 62], ⟨467, false, (219527/1000000)⟩⟩, ⟨.polynomial 5, [66, 64, 39], ⟨125, true, (31099/62500)⟩⟩, ⟨.polynomial 6, [59, 49, 42], ⟨349, true, (1627/4000)⟩⟩, ⟨.polynomial 7, [97, 84, 5, 91, 31], ⟨28, true, (106393/1000000)⟩⟩]
def state0 : List Endpoint := [⟨28, true, (106393/1000000)⟩, ⟨349, true, (1627/4000)⟩, ⟨125, true, (31099/62500)⟩, ⟨467, false, (219527/1000000)⟩, ⟨127, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩, ⟨25, true, (154363/500000)⟩, ⟨67, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [94, 82, 92, 87, 29], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [88, 81, 85, 83, 30], ⟨69, true, (230777/1000000)⟩⟩, ⟨.polynomial 10, [99, 72, 8, 75, 27], ⟨26, true, (102231/1000000)⟩⟩, ⟨.polynomial 11, [66, 58, 63, 62, 21], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [66, 56, 5, 61, 17], ⟨346, true, (10843/62500)⟩⟩, ⟨.polynomial 13, [64, 57, 63, 62, 18], ⟨356, true, (153353/1000000)⟩⟩, ⟨.polynomial 14, [85, 52, 78, 68, 30], ⟨347, true, (5947/25000)⟩⟩, ⟨.polynomial 15, [101, 76, 93, 85, 40], ⟨357, true, (37209/250000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (37209/250000)⟩, ⟨347, true, (5947/25000)⟩, ⟨356, true, (153353/1000000)⟩, ⟨346, true, (10843/62500)⟩, ⟨358, true, (2259/20000)⟩, ⟨26, true, (102231/1000000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨36, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 49, 62, 57, 24], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 17, [82, 62, 75, 4, 12], ⟨236, true, (56447/500000)⟩⟩, ⟨.polynomial 18, [99, 79, 96, 82, 20], ⟨27, true, (45581/250000)⟩⟩, ⟨.polynomial 19, [104, 51, 97, 64, 26], ⟨67, true, (110369/1000000)⟩⟩, ⟨.polynomial 20, [105, 47, 93, 63, 24], ⟨79, true, (23787/125000)⟩⟩, ⟨.polynomial 21, [99, 50, 0, 53, 20], ⟨579, true, (19047/200000)⟩⟩, ⟨.polynomial 22, [91, 49, 79, 65, 26], ⟨279, true, (34317/200000)⟩⟩, ⟨.polynomial 23, [87, 53, 80, 61, 19], ⟨478, true, (102863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (102863/1000000)⟩, ⟨279, true, (34317/200000)⟩, ⟨579, true, (19047/200000)⟩, ⟨79, true, (23787/125000)⟩, ⟨67, true, (110369/1000000)⟩, ⟨27, true, (45581/250000)⟩, ⟨236, true, (56447/500000)⟩, ⟨149, true, (2259/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 51, 67, 0, 28], ⟨479, true, (104779/1000000)⟩⟩, ⟨.polynomial 25, [73, 52, 68, 55, 25], ⟨378, true, (139977/1000000)⟩⟩, ⟨.polynomial 26, [18, 68, 98, 94, 37], ⟨38, true, (53751/500000)⟩⟩, ⟨.polynomial 27, [95, 62, 83, 79, 30], ⟨248, true, (36569/250000)⟩⟩, ⟨.polynomial 28, [102, 88, 56, 26, 100, 90, 25], ⟨258, true, (350099/1000000)⟩⟩, ⟨.polynomial 29, [78, 90, 74, 23, 77, 91, 48], ⟨167, true, (537/5000)⟩⟩, ⟨.polynomial 30, [79, 90, 74, 24, 76, 92, 49], ⟨169, true, (130373/1000000)⟩⟩, ⟨.polynomial 31, [69, 2, 61, 98, 68, 92, 44], ⟨478, true, (103051/1000000)⟩⟩]
def state3 : List Endpoint := [⟨478, true, (103051/1000000)⟩, ⟨169, true, (130373/1000000)⟩, ⟨167, true, (537/5000)⟩, ⟨258, true, (350099/1000000)⟩, ⟨248, true, (36569/250000)⟩, ⟨38, true, (53751/500000)⟩, ⟨378, true, (139977/1000000)⟩, ⟨479, true, (104779/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨478, true, (103051/1000000)⟩, ⟨169, true, (130373/1000000)⟩, ⟨167, true, (537/5000)⟩, ⟨248, true, (36569/250000)⟩, ⟨38, true, (53751/500000)⟩, ⟨378, true, (139977/1000000)⟩, ⟨479, true, (104779/1000000)⟩, ⟨279, true, (34317/200000)⟩, ⟨579, true, (19047/200000)⟩, ⟨67, true, (110369/1000000)⟩, ⟨27, true, (45581/250000)⟩, ⟨236, true, (56447/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨357, true, (37209/250000)⟩, ⟨356, true, (153353/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨26, true, (102231/1000000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (106393/1000000)⟩, ⟨349, true, (1627/4000)⟩, ⟨127, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨457, false, (75899677753/400000000000)⟩, ⟨389, false, (4184918561809/7843750000000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51630959097/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (16961658157777/31375000000000)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨24, false, (30536604396923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 28, 29, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 83, 84, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 100, 104, 106, 107, 109, 110, 112, 114, 115, 118, 120, 122] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [65, 68, 53, 11, 61, 74, 30], ⟨126, true, (30719/125000)⟩⟩, ⟨.polynomial 33, [76, 61, 54, 12, 74, 63, 22], ⟨346, true, (12511/62500)⟩⟩, ⟨.polynomial 34, [85, 59, 80, 22, 84, 61, 44], ⟨468, true, (13681/125000)⟩⟩, ⟨.polynomial 35, [81, 57, 50, 87, 20, 58, 42], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 36, [82, 12, 51, 85, 81, 55, 27], ⟨69, true, (269659/1000000)⟩⟩, ⟨.polynomial 36, [83, 13, 52, 86, 82, 56, 27], ⟨578, true, (196921/1000000)⟩⟩, ⟨.polynomial 37, [21, 15, 86, 66, 10, 57, 49], ⟨678, true, (19853/200000)⟩⟩, ⟨.polynomial 38, [73, 9, 63, 67, 72, 58, 36], ⟨467, true, (50937/500000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (50937/500000)⟩, ⟨678, true, (19853/200000)⟩, ⟨578, true, (196921/1000000)⟩, ⟨69, true, (269659/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (13681/125000)⟩, ⟨346, true, (12511/62500)⟩, ⟨126, true, (30719/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [18, 89, 78], ⟨25, true, (92081/250000)⟩⟩, ⟨.polynomial 40, [92, 87, 6], ⟨48, true, (36931/125000)⟩⟩, ⟨.polynomial 41, [91, 19, 61], ⟨56, true, (296369/1000000)⟩⟩, ⟨.polynomial 42, [92, 51, 5], ⟨78, false, (293287/500000)⟩⟩, ⟨.polynomial 43, [23, 83, 26], ⟨235, true, (359247/1000000)⟩⟩, ⟨.polynomial 44, [24, 81, 73], ⟨237, true, (149447/500000)⟩⟩, ⟨.polynomial 45, [88, 85, 10], ⟨245, true, (309163/1000000)⟩⟩, ⟨.polynomial 46, [51, 85, 39], ⟨245, false, (502277/1000000)⟩⟩]
def state5 : List Endpoint := [⟨245, false, (502277/1000000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨237, true, (149447/500000)⟩, ⟨235, true, (359247/1000000)⟩, ⟨78, false, (293287/500000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨48, true, (36931/125000)⟩, ⟨25, true, (92081/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [90, 84, 8], ⟨247, true, (143937/500000)⟩⟩, ⟨.polynomial 48, [87, 24, 25], ⟨259, true, (17991/50000)⟩⟩, ⟨.polynomial 49, [31, 76, 26], ⟨359, true, (337071/1000000)⟩⟩, ⟨.polynomial 50, [81, 79, 21], ⟨137, true, (1467/5000)⟩⟩, ⟨.polynomial 51, [82, 79, 21], ⟨139, true, (316373/1000000)⟩⟩, ⟨.polynomial 52, [26, 79, 67], ⟨389, true, (325977/1000000)⟩⟩, ⟨.polynomial 53, [75, 14, 24], ⟨146, true, (151137/500000)⟩⟩, ⟨.polynomial 54, [76, 23, 72], ⟨148, true, (289051/1000000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (289051/1000000)⟩, ⟨146, true, (151137/500000)⟩, ⟨389, true, (325977/1000000)⟩, ⟨139, true, (316373/1000000)⟩, ⟨137, true, (1467/5000)⟩, ⟨359, true, (337071/1000000)⟩, ⟨259, true, (17991/50000)⟩, ⟨247, true, (143937/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [16, 30, 72], ⟨469, true, (299653/1000000)⟩⟩, ⟨.polynomial 56, [76, 33, 73], ⟨569, true, (56247/200000)⟩⟩, ⟨.polynomial 57, [19, 74, 72], ⟨689, true, (57053/200000)⟩⟩, ⟨.polynomial 58, [9, 71], ⟨59, true, (18247/125000)⟩⟩, ⟨.polynomial 59, [15, 12], ⟨234, true, (91431/500000)⟩⟩, ⟨.polynomial 60, [10, 54], ⟨589, true, (80637/500000)⟩⟩, ⟨.polynomial 61, [1], ⟨123, true, (91431/500000)⟩⟩, ⟨.polynomial 62, [96], ⟨145, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (91431/500000)⟩, ⟨589, true, (80637/500000)⟩, ⟨234, true, (91431/500000)⟩, ⟨59, true, (18247/125000)⟩, ⟨689, true, (57053/200000)⟩, ⟨569, true, (56247/200000)⟩, ⟨469, true, (299653/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [95], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [78, 107, 116, 49, 77, 74], ⟨56, false, (62963/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [78, 104, 115, 44, 121, 77], ⟨37, false, (14853/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [79, 105, 116, 45, 120, 22], ⟨357, true, (161111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [80, 106, 117, 46, 26, 39, 91], ⟨478, true, (132117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 51, 26, 55, 116, 16, 89], ⟨169, true, (168529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 98, 47, 56, 28, 102, 1], ⟨468, true, (131487/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 90, 48, 120, 29, 94, 0], ⟨478, true, (34371/250000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (34371/250000)⟩, ⟨468, true, (131487/1000000)⟩, ⟨169, true, (168529/1000000)⟩, ⟨478, true, (132117/1000000)⟩, ⟨357, true, (161111/1000000)⟩, ⟨37, false, (14853/25000)⟩, ⟨56, false, (62963/125000)⟩, ⟨345, false, (153/500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (34371/250000)⟩, ⟨169, true, (168529/1000000)⟩, ⟨357, true, (161111/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (91431/500000)⟩, ⟨589, true, (80637/500000)⟩, ⟨234, true, (91431/500000)⟩, ⟨59, true, (18247/125000)⟩, ⟨689, true, (57053/200000)⟩, ⟨569, true, (56247/200000)⟩, ⟨469, true, (299653/1000000)⟩, ⟨148, true, (289051/1000000)⟩, ⟨146, true, (151137/500000)⟩, ⟨389, true, (325977/1000000)⟩, ⟨137, true, (1467/5000)⟩, ⟨247, true, (143937/500000)⟩, ⟨245, false, (502277/1000000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨237, true, (149447/500000)⟩, ⟨78, false, (293287/500000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨25, true, (92081/250000)⟩, ⟨467, true, (50937/500000)⟩, ⟨678, true, (19853/200000)⟩, ⟨69, true, (269659/1000000)⟩, ⟨346, true, (12511/62500)⟩, ⟨126, true, (30719/125000)⟩, ⟨167, true, (537/5000)⟩, ⟨38, true, (53751/500000)⟩, ⟨279, true, (34317/200000)⟩, ⟨67, true, (110369/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨28, true, (106393/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨389, false, (4184918561809/7843750000000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51630959097/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 28, 29, 31, 32, 33, 35, 38, 39, 42, 44, 47, 49, 52, 59, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 118, 119, 120, 121, 123, 124, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [20, 24, 80, 31, 87, 19, 79], ⟨236, true, (31411/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [50, 10, 26, 81, 51, 9], ⟨56, false, (482741/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [51, 11, 27, 82, 35, 74], ⟨268, true, (108263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [52, 12, 28, 83, 88, 65, 64], ⟨456, true, (30707/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [53, 13, 29, 84, 86, 10], ⟨568, true, (121491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [22, 1, 81, 83, 52, 68], ⟨146, false, (529049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [53, 66, 80, 22, 53], ⟨127, false, (495621/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [54, 67, 81, 23, 14, 77], ⟨347, true, (123669/500000)⟩⟩]
def state9 : List Endpoint := [⟨347, true, (123669/500000)⟩, ⟨127, false, (495621/1000000)⟩, ⟨146, false, (529049/1000000)⟩, ⟨568, true, (121491/500000)⟩, ⟨456, true, (30707/200000)⟩, ⟨268, true, (108263/1000000)⟩, ⟨56, false, (482741/1000000)⟩, ⟨236, true, (31411/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [55, 68, 82, 24, 13, 49], ⟨137, false, (238109/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [56, 69, 83, 25, 86, 41], ⟨479, true, (110733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [56, 33, 83, 88, 87, 40], ⟨269, true, (39701/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [57, 34, 84, 89, 4, 71], ⟨167, false, (246971/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 23, 1, 90, 91, 81, 26], ⟨368, true, (117719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 3, 43, 29, 92, 82, 27], ⟨378, true, (84759/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 23, 3, 11, 32, 76, 75], ⟨456, true, (20419/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [56, 28, 82, 41, 18, 19], ⟨456, false, (273533/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, false, (273533/1000000)⟩, ⟨456, true, (20419/125000)⟩, ⟨378, true, (84759/500000)⟩, ⟨368, true, (117719/1000000)⟩, ⟨167, false, (246971/1000000)⟩, ⟨269, true, (39701/200000)⟩, ⟨479, true, (110733/1000000)⟩, ⟨137, false, (238109/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [57, 76, 31, 8, 84, 79], ⟨157, true, (114979/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 0, 32, 19, 104, 39, 103], ⟨27, true, (92581/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 46, 84, 85, 87, 30, 18], ⟨468, true, (139973/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [54, 73, 83, 5, 48, 68], ⟨78, false, (276097/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 48, 43, 80, 81, 79, 30], ⟨579, true, (126089/1000000)⟩⟩, ⟨.polynomial 64, [79, 45], ⟨58, true, (139823/200000)⟩⟩, ⟨.polynomial 0, [53, 77], ⟨89, true, (710219/1000000)⟩⟩, ⟨.polynomial 65, [96, 51], ⟨124, true, (2829/4000)⟩⟩]
def state11 : List Endpoint := [⟨124, true, (2829/4000)⟩, ⟨89, true, (710219/1000000)⟩, ⟨58, true, (139823/200000)⟩, ⟨579, true, (126089/1000000)⟩, ⟨78, false, (276097/500000)⟩, ⟨468, true, (139973/1000000)⟩, ⟨27, true, (92581/500000)⟩, ⟨157, true, (114979/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [90, 47], ⟨134, true, (175431/250000)⟩⟩, ⟨.polynomial 1, [7, 108, 100], ⟨25, true, (185581/500000)⟩⟩, ⟨.polynomial 67, [110, 106, 7], ⟨48, true, (325973/1000000)⟩⟩, ⟨.polynomial 68, [26, 16, 92], ⟨239, true, (417149/1000000)⟩⟩, ⟨.polynomial 69, [106, 104, 13], ⟨245, true, (43669/125000)⟩⟩, ⟨.polynomial 70, [31, 93, 8], ⟨359, true, (1901/5000)⟩⟩, ⟨.polynomial 71, [97, 17, 87], ⟨138, true, (303719/1000000)⟩⟩, ⟨.polynomial 72, [98, 96, 32], ⟨139, true, (354529/1000000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (354529/1000000)⟩, ⟨138, true, (303719/1000000)⟩, ⟨359, true, (1901/5000)⟩, ⟨245, true, (43669/125000)⟩, ⟨239, true, (417149/1000000)⟩, ⟨48, true, (325973/1000000)⟩, ⟨25, true, (185581/500000)⟩, ⟨134, true, (175431/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨139, true, (354529/1000000)⟩, ⟨138, true, (303719/1000000)⟩, ⟨359, true, (1901/5000)⟩, ⟨245, true, (43669/125000)⟩, ⟨239, true, (417149/1000000)⟩, ⟨48, true, (325973/1000000)⟩, ⟨25, true, (185581/500000)⟩, ⟨134, true, (175431/250000)⟩, ⟨124, true, (2829/4000)⟩, ⟨89, true, (710219/1000000)⟩, ⟨58, true, (139823/200000)⟩, ⟨579, true, (126089/1000000)⟩, ⟨78, false, (276097/500000)⟩, ⟨468, true, (139973/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨378, true, (84759/500000)⟩, ⟨167, false, (246971/1000000)⟩, ⟨479, true, (110733/1000000)⟩, ⟨127, false, (495621/1000000)⟩, ⟨146, false, (529049/1000000)⟩, ⟨568, true, (121491/500000)⟩, ⟨56, false, (482741/1000000)⟩, ⟨478, true, (34371/250000)⟩, ⟨345, false, (153/500)⟩, ⟨234, true, (91431/500000)⟩, ⟨689, true, (57053/200000)⟩, ⟨137, true, (1467/5000)⟩, ⟨247, true, (143937/500000)⟩, ⟨245, false, (502277/1000000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨467, true, (50937/500000)⟩, ⟨69, true, (269659/1000000)⟩, ⟨126, true, (30719/125000)⟩, ⟨38, true, (53751/500000)⟩, ⟨67, true, (110369/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51630959097/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 20, 22, 25, 26, 27, 30, 32, 35, 39, 41, 47, 48, 49, 53, 55, 57, 59, 61, 63, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [15, 63, 54], ⟨389, true, (177759/500000)⟩⟩, ⟨.polynomial 74, [60, 23, 57], ⟨148, true, (80871/250000)⟩⟩, ⟨.polynomial 75, [32, 19, 57], ⟨469, true, (305607/1000000)⟩⟩, ⟨.polynomial 76, [60, 14, 58], ⟨569, true, (312089/1000000)⟩⟩, ⟨.polynomial 7, [86, 14, 10, 37, 56], ⟨28, true, (59851/500000)⟩⟩, ⟨.polynomial 11, [74, 6, 73, 72, 46], ⟨358, true, (116433/1000000)⟩⟩, ⟨.polynomial 13, [73, 70, 8, 72, 43], ⟨356, true, (169303/1000000)⟩⟩, ⟨.polynomial 14, [31, 66, 34, 14, 54], ⟨347, true, (1999/8000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (1999/8000)⟩, ⟨356, true, (169303/1000000)⟩, ⟨358, true, (116433/1000000)⟩, ⟨28, true, (59851/500000)⟩, ⟨569, true, (312089/1000000)⟩, ⟨469, true, (305607/1000000)⟩, ⟨148, true, (80871/250000)⟩, ⟨389, true, (177759/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [15, 66, 8, 70, 47], ⟨149, true, (31103/250000)⟩⟩, ⟨.polynomial 77, [90, 83, 38, 85, 23], ⟨26, true, (132383/1000000)⟩⟩, ⟨.polynomial 78, [42, 75, 81, 76, 26], ⟨236, true, (127561/1000000)⟩⟩, ⟨.polynomial 79, [87, 31, 85, 24, 25], ⟨268, true, (65101/500000)⟩⟩, ⟨.polynomial 80, [88, 8, 86, 9, 26], ⟨269, true, (210013/1000000)⟩⟩, ⟨.polynomial 24, [5, 67, 76, 35, 49], ⟨479, true, (119113/1000000)⟩⟩, ⟨.polynomial 26, [9, 13, 23, 91, 56], ⟨38, true, (12391/100000)⟩⟩, ⟨.polynomial 81, [92, 46, 14, 5, 19, 93, 57], ⟨36, true, (126569/1000000)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (126569/1000000)⟩, ⟨38, true, (12391/100000)⟩, ⟨479, true, (119113/1000000)⟩, ⟨269, true, (210013/1000000)⟩, ⟨268, true, (65101/500000)⟩, ⟨236, true, (127561/1000000)⟩, ⟨26, true, (132383/1000000)⟩, ⟨149, true, (31103/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [23, 87, 75, 5, 42, 92, 56], ⟨126, true, (127039/500000)⟩⟩, ⟨.polynomial 33, [25, 82, 76, 6, 44, 83, 35], ⟨346, true, (26333/125000)⟩⟩, ⟨.polynomial 82, [47, 17, 96, 20, 28, 82, 69], ⟨568, true, (250977/1000000)⟩⟩, ⟨.polynomial 83, [2, 82, 90, 19, 91, 83, 67], ⟨167, true, (2273/20000)⟩⟩, ⟨.polynomial 84, [13, 79, 77, 27, 85, 82, 39], ⟨357, true, (87413/500000)⟩⟩, ⟨.polynomial 36, [99, 32, 46, 101, 30, 78, 56], ⟨69, true, (70781/250000)⟩⟩, ⟨.polynomial 37, [16, 56, 32, 87, 7, 79, 74], ⟨678, true, (25497/250000)⟩⟩, ⟨.polynomial 38, [92, 3, 85, 88, 30, 80, 62], ⟨467, true, (51787/500000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (51787/500000)⟩, ⟨678, true, (25497/250000)⟩, ⟨69, true, (70781/250000)⟩, ⟨357, true, (87413/500000)⟩, ⟨167, true, (2273/20000)⟩, ⟨568, true, (250977/1000000)⟩, ⟨346, true, (26333/125000)⟩, ⟨126, true, (127039/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [27, 79, 98, 10, 100, 35, 38], ⟨279, true, (40429/200000)⟩⟩, ⟨.polynomial 43, [14, 99, 18], ⟨235, true, (48733/125000)⟩⟩, ⟨.polynomial 44, [15, 97, 91], ⟨237, true, (313561/1000000)⟩⟩, ⟨.polynomial 47, [103, 98, 3], ⟨247, true, (144787/500000)⟩⟩, ⟨.polynomial 86, [102, 16, 9], ⟨258, true, (474179/1000000)⟩⟩, ⟨.polynomial 48, [102, 4, 40], ⟨259, true, (210617/500000)⟩⟩, ⟨.polynomial 49, [9, 93, 41], ⟨359, true, (78783/200000)⟩⟩, ⟨.polynomial 50, [97, 96, 11], ⟨137, true, (5993/20000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (5993/20000)⟩, ⟨359, true, (78783/200000)⟩, ⟨259, true, (210617/500000)⟩, ⟨258, true, (474179/1000000)⟩, ⟨247, true, (144787/500000)⟩, ⟨237, true, (313561/1000000)⟩, ⟨235, true, (48733/125000)⟩, ⟨279, true, (40429/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [91, 8, 12], ⟨146, true, (19389/62500)⟩⟩, ⟨.polynomial 55, [9, 19, 88], ⟨469, true, (315687/1000000)⟩⟩, ⟨.polynomial 57, [11, 89, 88], ⟨689, true, (71997/250000)⟩⟩, ⟨.polynomial 58, [5, 88], ⟨59, true, (170891/1000000)⟩⟩, ⟨.polynomial 59, [10, 64], ⟨234, true, (99223/500000)⟩⟩, ⟨.polynomial 61, [0], ⟨123, true, (99223/500000)⟩⟩, ⟨.polynomial 62, [45], ⟨145, false, (74569/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [91, 32, 68, 23, 118, 39, 97], ⟨169, true, (18143/100000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (18143/100000)⟩, ⟨145, false, (74569/250000)⟩, ⟨123, true, (99223/500000)⟩, ⟨234, true, (99223/500000)⟩, ⟨59, true, (170891/1000000)⟩, ⟨689, true, (71997/250000)⟩, ⟨469, true, (315687/1000000)⟩, ⟨146, true, (19389/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨169, true, (18143/100000)⟩, ⟨145, false, (74569/250000)⟩, ⟨123, true, (99223/500000)⟩, ⟨234, true, (99223/500000)⟩, ⟨59, true, (170891/1000000)⟩, ⟨689, true, (71997/250000)⟩, ⟨469, true, (315687/1000000)⟩, ⟨146, true, (19389/62500)⟩, ⟨137, true, (5993/20000)⟩, ⟨359, true, (78783/200000)⟩, ⟨258, true, (474179/1000000)⟩, ⟨247, true, (144787/500000)⟩, ⟨237, true, (313561/1000000)⟩, ⟨279, true, (40429/200000)⟩, ⟨467, true, (51787/500000)⟩, ⟨678, true, (25497/250000)⟩, ⟨69, true, (70781/250000)⟩, ⟨357, true, (87413/500000)⟩, ⟨167, true, (2273/20000)⟩, ⟨568, true, (250977/1000000)⟩, ⟨346, true, (26333/125000)⟩, ⟨126, true, (127039/500000)⟩, ⟨479, true, (119113/1000000)⟩, ⟨269, true, (210013/1000000)⟩, ⟨268, true, (65101/500000)⟩, ⟨149, true, (31103/250000)⟩, ⟨569, true, (312089/1000000)⟩, ⟨148, true, (80871/250000)⟩, ⟨389, true, (177759/500000)⟩, ⟨245, true, (43669/125000)⟩, ⟨48, true, (325973/1000000)⟩, ⟨134, true, (175431/250000)⟩, ⟨89, true, (710219/1000000)⟩, ⟨78, false, (276097/500000)⟩, ⟨468, true, (139973/1000000)⟩, ⟨146, false, (529049/1000000)⟩, ⟨56, false, (482741/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨67, true, (110369/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51630959097/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 31, 36, 38, 39, 43, 45, 47, 49, 52, 53, 59, 61, 63, 68, 69, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [36, 63, 40, 84, 30, 67, 34], ⟨478, true, (146931/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [34, 16, 83, 41, 87, 13, 82], ⟨236, true, (65073/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [57, 7, 18, 84, 58, 6], ⟨56, false, (238687/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [56, 68, 79, 14, 56], ⟨127, false, (493921/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 69, 80, 15, 7, 35], ⟨347, true, (252889/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 70, 81, 16, 7, 52], ⟨137, false, (94573/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [58, 20, 81, 86, 2, 71], ⟨167, false, (246051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 29, 20, 18, 88, 80, 35], ⟨378, true, (17973/100000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (17973/100000)⟩, ⟨167, false, (246051/1000000)⟩, ⟨137, false, (94573/200000)⟩, ⟨347, true, (252889/1000000)⟩, ⟨127, false, (493921/1000000)⟩, ⟨56, false, (238687/500000)⟩, ⟨236, true, (65073/500000)⟩, ⟨478, true, (146931/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 13, 31, 32, 37, 75, 74], ⟨456, true, (177229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [56, 16, 80, 29, 46, 10], ⟨456, false, (67919/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 28, 80, 81, 83, 37, 9], ⟨468, true, (18617/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [54, 11, 80, 82, 83, 20], ⟨356, true, (34293/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [47, 30, 26, 77, 78, 76, 38], ⟨579, true, (131513/1000000)⟩⟩, ⟨.polynomial 64, [76, 28], ⟨58, true, (350919/500000)⟩⟩, ⟨.polynomial 65, [89, 32], ⟨124, true, (1427/2000)⟩⟩, ⟨.polynomial 66, [85, 29], ⟨134, true, (10991/15625)⟩⟩]
def state19 : List Endpoint := [⟨134, true, (10991/15625)⟩, ⟨124, true, (1427/2000)⟩, ⟨58, true, (350919/500000)⟩, ⟨579, true, (131513/1000000)⟩, ⟨356, true, (34293/200000)⟩, ⟨468, true, (18617/125000)⟩, ⟨456, false, (67919/250000)⟩, ⟨456, true, (177229/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [101, 98, 5], ⟨48, true, (41867/125000)⟩⟩, ⟨.polynomial 87, [15, 95, 5], ⟨235, true, (394611/1000000)⟩⟩, ⟨.polynomial 68, [16, 41, 87], ⟨239, true, (433159/1000000)⟩⟩, ⟨.polynomial 69, [99, 97, 10], ⟨245, true, (363229/1000000)⟩⟩, ⟨.polynomial 6, [15, 88, 42], ⟨349, true, (232501/500000)⟩⟩, ⟨.polynomial 70, [38, 89, 8], ⟨359, true, (399339/1000000)⟩⟩, ⟨.polynomial 72, [93, 91, 22], ⟨139, true, (36743/100000)⟩⟩, ⟨.polynomial 73, [15, 91, 83], ⟨389, true, (36573/100000)⟩⟩]
def state20 : List Endpoint := [⟨389, true, (36573/100000)⟩, ⟨139, true, (36743/100000)⟩, ⟨359, true, (399339/1000000)⟩, ⟨349, true, (232501/500000)⟩, ⟨245, true, (363229/1000000)⟩, ⟨239, true, (433159/1000000)⟩, ⟨235, true, (394611/1000000)⟩, ⟨48, true, (41867/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨389, true, (36573/100000)⟩, ⟨139, true, (36743/100000)⟩, ⟨359, true, (399339/1000000)⟩, ⟨349, true, (232501/500000)⟩, ⟨245, true, (363229/1000000)⟩, ⟨239, true, (433159/1000000)⟩, ⟨235, true, (394611/1000000)⟩, ⟨48, true, (41867/125000)⟩, ⟨134, true, (10991/15625)⟩, ⟨124, true, (1427/2000)⟩, ⟨58, true, (350919/500000)⟩, ⟨579, true, (131513/1000000)⟩, ⟨468, true, (18617/125000)⟩, ⟨456, false, (67919/250000)⟩, ⟨167, false, (246051/1000000)⟩, ⟨127, false, (493921/1000000)⟩, ⟨56, false, (238687/500000)⟩, ⟨478, true, (146931/1000000)⟩, ⟨145, false, (74569/250000)⟩, ⟨234, true, (99223/500000)⟩, ⟨689, true, (71997/250000)⟩, ⟨469, true, (315687/1000000)⟩, ⟨137, true, (5993/20000)⟩, ⟨258, true, (474179/1000000)⟩, ⟨247, true, (144787/500000)⟩, ⟨69, true, (70781/250000)⟩, ⟨568, true, (250977/1000000)⟩, ⟨126, true, (127039/500000)⟩, ⟨149, true, (31103/250000)⟩, ⟨89, true, (710219/1000000)⟩, ⟨146, false, (529049/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨67, true, (110369/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (51630959097/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 20, 21, 23, 25, 27, 29, 30, 32, 34, 35, 40, 43, 45, 49, 56, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 74, [58, 17, 55], ⟨148, true, (332931/1000000)⟩⟩, ⟨.polynomial 76, [57, 12, 55], ⟨569, true, (317513/1000000)⟩⟩, ⟨.polynomial 13, [67, 64, 4, 66, 39], ⟨356, true, (1077/6250)⟩⟩, ⟨.polynomial 14, [22, 61, 27, 11, 49], ⟨347, true, (253451/1000000)⟩⟩, ⟨.polynomial 88, [8, 32, 13, 63, 48], ⟨145, true, (127263/1000000)⟩⟩, ⟨.polynomial 16, [13, 62, 6, 0, 44], ⟨149, true, (25597/200000)⟩⟩, ⟨.polynomial 77, [84, 77, 39, 79, 19], ⟨26, true, (16661/125000)⟩⟩, ⟨.polynomial 78, [34, 70, 75, 71, 21], ⟨236, true, (26237/200000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (26237/200000)⟩, ⟨26, true, (16661/125000)⟩, ⟨149, true, (25597/200000)⟩, ⟨145, true, (127263/1000000)⟩, ⟨347, true, (253451/1000000)⟩, ⟨356, true, (1077/6250)⟩, ⟨569, true, (317513/1000000)⟩, ⟨148, true, (332931/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 79, [81, 34, 79, 20, 21], ⟨268, true, (68449/500000)⟩⟩, ⟨.polynomial 80, [82, 7, 80, 30, 22], ⟨269, true, (54189/250000)⟩⟩, ⟨.polynomial 24, [6, 63, 71, 27, 46], ⟨479, true, (61559/500000)⟩⟩, ⟨.polynomial 81, [85, 36, 11, 4, 16, 86, 52], ⟨36, true, (131617/1000000)⟩⟩, ⟨.polynomial 89, [20, 82, 70, 18, 34, 16, 55], ⟨347, true, (51483/200000)⟩⟩, ⟨.polynomial 90, [66, 84, 33, 83, 67, 36, 55], ⟨678, true, (105619/1000000)⟩⟩, ⟨.polynomial 32, [22, 82, 72, 6, 36, 87, 54], ⟨126, true, (256697/1000000)⟩⟩, ⟨.polynomial 33, [24, 78, 73, 7, 39, 79, 30], ⟨346, true, (3337/15625)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (3337/15625)⟩, ⟨126, true, (256697/1000000)⟩, ⟨678, true, (105619/1000000)⟩, ⟨347, true, (51483/200000)⟩, ⟨36, true, (131617/1000000)⟩, ⟨479, true, (61559/500000)⟩, ⟨269, true, (54189/250000)⟩, ⟨268, true, (68449/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 82, [49, 16, 91, 18, 26, 78, 66], ⟨568, true, (257149/1000000)⟩⟩, ⟨.polynomial 91, [90, 78, 85, 20, 41, 79, 64], ⟨467, true, (52341/500000)⟩⟩, ⟨.polynomial 83, [3, 79, 86, 19, 87, 80, 65], ⟨167, true, (115567/1000000)⟩⟩, ⟨.polynomial 84, [16, 77, 75, 27, 82, 14, 49], ⟨357, true, (35263/200000)⟩⟩, ⟨.polynomial 36, [95, 31, 40, 97, 49, 76, 55], ⟨69, true, (14259/50000)⟩⟩, ⟨.polynomial 85, [25, 75, 92, 10, 94, 32, 34], ⟨279, true, (42301/200000)⟩⟩, ⟨.polynomial 92, [10, 1, 84], ⟨39, true, (509797/1000000)⟩⟩, ⟨.polynomial 43, [15, 94, 20], ⟨235, true, (79301/200000)⟩⟩]
def state23 : List Endpoint := [⟨235, true, (79301/200000)⟩, ⟨39, true, (509797/1000000)⟩, ⟨279, true, (42301/200000)⟩, ⟨69, true, (14259/50000)⟩, ⟨357, true, (35263/200000)⟩, ⟨167, true, (115567/1000000)⟩, ⟨467, true, (52341/500000)⟩, ⟨568, true, (257149/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 93, [16, 14, 86], ⟨239, true, (440941/1000000)⟩⟩, ⟨.polynomial 94, [29, 71, 43], ⟨125, false, (405771/500000)⟩⟩, ⟨.polynomial 95, [72, 99, 11], ⟨146, false, (263399/500000)⟩⟩, ⟨.polynomial 47, [100, 95, 9], ⟨247, true, (145341/500000)⟩⟩, ⟨.polynomial 86, [99, 19, 11], ⟨258, true, (487047/1000000)⟩⟩, ⟨.polynomial 48, [99, 7, 40], ⟨259, true, (218009/500000)⟩⟩, ⟨.polynomial 96, [98, 21, 16], ⟨278, true, (335517/1000000)⟩⟩, ⟨.polynomial 97, [18, 92, 20], ⟨349, true, (473533/1000000)⟩⟩]
def state24 : List Endpoint := [⟨349, true, (473533/1000000)⟩, ⟨278, true, (335517/1000000)⟩, ⟨259, true, (218009/500000)⟩, ⟨258, true, (487047/1000000)⟩, ⟨247, true, (145341/500000)⟩, ⟨146, false, (263399/500000)⟩, ⟨125, false, (405771/500000)⟩, ⟨239, true, (440941/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 49, [12, 93, 43], ⟨359, true, (100207/250000)⟩⟩, ⟨.polynomial 50, [97, 96, 14], ⟨137, true, (301567/1000000)⟩⟩, ⟨.polynomial 53, [92, 16, 15], ⟨146, true, (313249/1000000)⟩⟩, ⟨.polynomial 55, [17, 24, 89], ⟨469, true, (401/1250)⟩⟩, ⟨.polynomial 57, [22, 90, 89], ⟨689, true, (291619/1000000)⟩⟩, ⟨.polynomial 58, [7, 89], ⟨59, true, (176889/1000000)⟩⟩, ⟨.polynomial 59, [14, 70], ⟨234, true, (201827/1000000)⟩⟩, ⟨.polynomial 61, [0], ⟨123, true, (201827/1000000)⟩⟩]
def state25 : List Endpoint := [⟨123, true, (201827/1000000)⟩, ⟨234, true, (201827/1000000)⟩, ⟨59, true, (176889/1000000)⟩, ⟨689, true, (291619/1000000)⟩, ⟨469, true, (401/1250)⟩, ⟨146, true, (313249/1000000)⟩, ⟨137, true, (301567/1000000)⟩, ⟨359, true, (100207/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 62, [35], ⟨134, false, (872737/1000000)⟩⟩, ⟨.polynomial 62, [49], ⟨145, false, (4634/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 39, 75, 30, 118, 43, 99], ⟨169, true, (185793/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 99, 77, 120, 50, 103, 55], ⟨478, true, (15103/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [92, 7, 23, 119, 93, 6], ⟨56, false, (473107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [91, 103, 114, 17, 91], ⟨127, false, (492813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [92, 104, 115, 18, 6, 5], ⟨137, false, (93857/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 36, 25, 19, 121, 113, 47], ⟨378, true, (22931/125000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (22931/125000)⟩, ⟨137, false, (93857/200000)⟩, ⟨127, false, (492813/1000000)⟩, ⟨56, false, (473107/1000000)⟩, ⟨478, true, (15103/100000)⟩, ⟨169, true, (185793/1000000)⟩, ⟨145, false, (4634/15625)⟩, ⟨134, false, (872737/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨378, true, (22931/125000)⟩, ⟨137, false, (93857/200000)⟩, ⟨127, false, (492813/1000000)⟩, ⟨56, false, (473107/1000000)⟩, ⟨478, true, (15103/100000)⟩, ⟨169, true, (185793/1000000)⟩, ⟨145, false, (4634/15625)⟩, ⟨134, false, (872737/1000000)⟩, ⟨689, true, (291619/1000000)⟩, ⟨469, true, (401/1250)⟩, ⟨146, true, (313249/1000000)⟩, ⟨137, true, (301567/1000000)⟩, ⟨359, true, (100207/250000)⟩, ⟨349, true, (473533/1000000)⟩, ⟨278, true, (335517/1000000)⟩, ⟨258, true, (487047/1000000)⟩, ⟨247, true, (145341/500000)⟩, ⟨146, false, (263399/500000)⟩, ⟨125, false, (405771/500000)⟩, ⟨239, true, (440941/1000000)⟩, ⟨39, true, (509797/1000000)⟩, ⟨279, true, (42301/200000)⟩, ⟨69, true, (14259/50000)⟩, ⟨357, true, (35263/200000)⟩, ⟨167, true, (115567/1000000)⟩, ⟨467, true, (52341/500000)⟩, ⟨568, true, (257149/1000000)⟩, ⟨346, true, (3337/15625)⟩, ⟨678, true, (105619/1000000)⟩, ⟨347, true, (51483/200000)⟩, ⟨269, true, (54189/250000)⟩, ⟨268, true, (68449/500000)⟩, ⟨236, true, (26237/200000)⟩, ⟨149, true, (25597/200000)⟩, ⟨569, true, (317513/1000000)⟩, ⟨148, true, (332931/1000000)⟩, ⟨245, true, (363229/1000000)⟩, ⟨89, true, (710219/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨139, false, (925666838569/1568750000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 38, 39, 40, 42, 46, 47, 52, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [47, 8, 30, 31, 36, 65, 64], ⟨456, true, (45727/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [48, 59, 22, 15, 37, 66, 65], ⟨457, true, (15209/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 12, 71, 29, 40, 8], ⟨456, false, (271087/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 27, 71, 72, 74, 38, 7], ⟨468, true, (9503/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [47, 9, 71, 73, 74, 16], ⟨356, true, (34511/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 29, 30, 68, 69, 67, 39], ⟨579, true, (26527/200000)⟩⟩, ⟨.polynomial 64, [67, 34], ⟨58, true, (705469/1000000)⟩⟩, ⟨.polynomial 65, [80, 31], ⟨124, true, (715417/1000000)⟩⟩]
def state27 : List Endpoint := [⟨124, true, (715417/1000000)⟩, ⟨58, true, (705469/1000000)⟩, ⟨579, true, (26527/200000)⟩, ⟨356, true, (34511/200000)⟩, ⟨468, true, (9503/62500)⟩, ⟨456, false, (271087/1000000)⟩, ⟨457, true, (15209/125000)⟩, ⟨456, true, (45727/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 66, [76, 33], ⟨134, true, (176133/250000)⟩⟩, ⟨.polynomial 67, [92, 89, 5], ⟨48, true, (5282/15625)⟩⟩, ⟨.polynomial 87, [42, 86, 5], ⟨235, true, (19837/50000)⟩⟩, ⟨.polynomial 69, [89, 87, 10], ⟨245, true, (92227/250000)⟩⟩, ⟨.polynomial 70, [35, 78, 6], ⟨359, true, (8039/20000)⟩⟩, ⟨.polynomial 72, [82, 80, 18], ⟨139, true, (371793/1000000)⟩⟩, ⟨.polynomial 73, [14, 80, 72], ⟨389, true, (46181/125000)⟩⟩, ⟨.polynomial 74, [78, 19, 75], ⟨148, true, (33703/100000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (33703/100000)⟩, ⟨389, true, (46181/125000)⟩, ⟨139, true, (371793/1000000)⟩, ⟨359, true, (8039/20000)⟩, ⟨245, true, (92227/250000)⟩, ⟨235, true, (19837/50000)⟩, ⟨48, true, (5282/15625)⟩, ⟨134, true, (176133/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 76, [77, 10, 75], ⟨569, true, (63727/200000)⟩⟩, ⟨.polynomial 13, [87, 84, 4, 86, 60], ⟨356, true, (172731/1000000)⟩⟩, ⟨.polynomial 88, [6, 51, 10, 82, 67], ⟨145, true, (8111/62500)⟩⟩, ⟨.polynomial 16, [10, 81, 5, 0, 64], ⟨149, true, (64901/500000)⟩⟩, ⟨.polynomial 77, [103, 96, 60, 98, 17], ⟨26, true, (66789/500000)⟩⟩, ⟨.polynomial 98, [99, 3, 97, 48, 18], ⟨236, true, (5301/40000)⟩⟩, ⟨.polynomial 79, [100, 48, 98, 18, 19], ⟨268, true, (7019/50000)⟩⟩, ⟨.polynomial 80, [101, 6, 99, 32, 20], ⟨269, true, (109683/500000)⟩⟩]
def state29 : List Endpoint := [⟨269, true, (109683/500000)⟩, ⟨268, true, (7019/50000)⟩, ⟨236, true, (5301/40000)⟩, ⟨26, true, (66789/500000)⟩, ⟨149, true, (64901/500000)⟩, ⟨145, true, (8111/62500)⟩, ⟨356, true, (172731/1000000)⟩, ⟨569, true, (63727/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 24, [53, 82, 90, 28, 66], ⟨479, true, (125597/1000000)⟩⟩, ⟨.polynomial 81, [104, 47, 10, 4, 44, 105, 72], ⟨36, true, (33337/250000)⟩⟩, ⟨.polynomial 89, [17, 101, 89, 15, 37, 14, 44], ⟨347, true, (263287/1000000)⟩⟩, ⟨.polynomial 90, [85, 103, 35, 102, 86, 42, 75], ⟨678, true, (107657/1000000)⟩⟩, ⟨.polynomial 32, [19, 101, 91, 6, 39, 106, 74], ⟨126, true, (51537/200000)⟩⟩, ⟨.polynomial 99, [17, 97, 27, 7, 104, 56, 79], ⟨356, true, (86671/500000)⟩⟩, ⟨.polynomial 33, [22, 98, 93, 8, 46, 99, 32], ⟨346, true, (26859/125000)⟩⟩, ⟨.polynomial 100, [71, 97, 92, 51, 113, 98, 75], ⟨67, true, (55527/500000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (55527/500000)⟩, ⟨346, true, (26859/125000)⟩, ⟨356, true, (86671/500000)⟩, ⟨126, true, (51537/200000)⟩, ⟨678, true, (107657/1000000)⟩, ⟨347, true, (263287/1000000)⟩, ⟨36, true, (33337/250000)⟩, ⟨479, true, (125597/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨67, true, (55527/500000)⟩, ⟨346, true, (26859/125000)⟩, ⟨356, true, (86671/500000)⟩, ⟨126, true, (51537/200000)⟩, ⟨678, true, (107657/1000000)⟩, ⟨347, true, (263287/1000000)⟩, ⟨36, true, (33337/250000)⟩, ⟨479, true, (125597/1000000)⟩, ⟨269, true, (109683/500000)⟩, ⟨268, true, (7019/50000)⟩, ⟨236, true, (5301/40000)⟩, ⟨149, true, (64901/500000)⟩, ⟨145, true, (8111/62500)⟩, ⟨569, true, (63727/200000)⟩, ⟨148, true, (33703/100000)⟩, ⟨389, true, (46181/125000)⟩, ⟨139, true, (371793/1000000)⟩, ⟨359, true, (8039/20000)⟩, ⟨245, true, (92227/250000)⟩, ⟨48, true, (5282/15625)⟩, ⟨134, true, (176133/250000)⟩, ⟨58, true, (705469/1000000)⟩, ⟨579, true, (26527/200000)⟩, ⟨468, true, (9503/62500)⟩, ⟨456, false, (271087/1000000)⟩, ⟨56, false, (473107/1000000)⟩, ⟨145, false, (4634/15625)⟩, ⟨689, true, (291619/1000000)⟩, ⟨349, true, (473533/1000000)⟩, ⟨247, true, (145341/500000)⟩, ⟨146, false, (263399/500000)⟩, ⟨89, true, (710219/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨56, true, (296369/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 28, 29, 35, 38, 40, 45, 48, 49, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 82, [34, 15, 73, 17, 21, 60, 48], ⟨568, true, (259201/1000000)⟩⟩, ⟨.polynomial 91, [72, 60, 67, 29, 30, 61, 46], ⟨467, true, (6617/62500)⟩⟩, ⟨.polynomial 83, [5, 61, 68, 18, 69, 62, 47], ⟨167, true, (29057/250000)⟩⟩, ⟨.polynomial 84, [5, 59, 57, 23, 64, 15, 33], ⟨357, true, (5559/31250)⟩⟩, ⟨.polynomial 36, [77, 26, 31, 79, 35, 58, 39], ⟨69, true, (14319/50000)⟩⟩, ⟨.polynomial 85, [23, 57, 74, 12, 76, 27, 29], ⟨279, true, (53787/250000)⟩⟩, ⟨.polynomial 92, [12, 1, 66], ⟨39, true, (64091/125000)⟩⟩, ⟨.polynomial 41, [82, 7, 61], ⟨56, true, (148527/500000)⟩⟩]
def state31 : List Endpoint := [⟨56, true, (148527/500000)⟩, ⟨39, true, (64091/125000)⟩, ⟨279, true, (53787/250000)⟩, ⟨69, true, (14319/50000)⟩, ⟨357, true, (5559/31250)⟩, ⟨167, true, (29057/250000)⟩, ⟨467, true, (6617/62500)⟩, ⟨568, true, (259201/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [18, 77, 10], ⟨235, true, (398867/1000000)⟩⟩, ⟨.polynomial 93, [19, 17, 69], ⟨239, true, (444891/1000000)⟩⟩, ⟨.polynomial 94, [28, 54, 36], ⟨125, false, (804163/1000000)⟩⟩, ⟨.polynomial 95, [55, 82, 14], ⟨146, false, (52581/100000)⟩⟩, ⟨.polynomial 47, [83, 78, 10], ⟨247, true, (9121/31250)⟩⟩, ⟨.polynomial 86, [82, 22, 12], ⟨258, true, (492581/1000000)⟩⟩, ⟨.polynomial 48, [82, 8, 36], ⟨259, true, (440783/1000000)⟩⟩, ⟨.polynomial 96, [81, 24, 19], ⟨278, true, (341037/1000000)⟩⟩]
def state32 : List Endpoint := [⟨278, true, (341037/1000000)⟩, ⟨259, true, (440783/1000000)⟩, ⟨258, true, (492581/1000000)⟩, ⟨247, true, (9121/31250)⟩, ⟨146, false, (52581/100000)⟩, ⟨125, false, (804163/1000000)⟩, ⟨239, true, (444891/1000000)⟩, ⟨235, true, (398867/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 97, [21, 75, 23], ⟨349, true, (120471/250000)⟩⟩, ⟨.polynomial 50, [79, 78, 14], ⟨137, true, (75557/250000)⟩⟩, ⟨.polynomial 53, [74, 16, 15], ⟨146, true, (3151/10000)⟩⟩, ⟨.polynomial 55, [17, 26, 71], ⟨469, true, (324469/1000000)⟩⟩, ⟨.polynomial 57, [24, 72, 71], ⟨689, true, (293657/1000000)⟩⟩, ⟨.polynomial 58, [6, 71], ⟨59, true, (89411/500000)⟩⟩, ⟨.polynomial 59, [13, 55], ⟨234, true, (203029/1000000)⟩⟩, ⟨.polynomial 61, [0], ⟨123, true, (203029/1000000)⟩⟩]
def state33 : List Endpoint := [⟨123, true, (203029/1000000)⟩, ⟨234, true, (203029/1000000)⟩, ⟨59, true, (89411/500000)⟩, ⟨689, true, (293657/1000000)⟩, ⟨469, true, (324469/1000000)⟩, ⟨146, true, (3151/10000)⟩, ⟨137, true, (75557/250000)⟩, ⟨349, true, (120471/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 62, [36], ⟨134, false, (54389/62500)⟩⟩, ⟨.polynomial 62, [45], ⟨145, false, (73867/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 28, 18, 32, 100, 42, 81], ⟨169, true, (93743/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 81, 27, 102, 46, 85, 50], ⟨478, true, (152777/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [74, 7, 23, 101, 75, 6], ⟨56, false, (29429/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [73, 85, 96, 16, 73], ⟨127, false, (491623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [74, 86, 97, 17, 6, 5], ⟨137, false, (466563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 38, 25, 18, 103, 95, 46], ⟨378, true, (185057/1000000)⟩⟩]
def state34 : List Endpoint := [⟨378, true, (185057/1000000)⟩, ⟨137, false, (466563/1000000)⟩, ⟨127, false, (491623/1000000)⟩, ⟨56, false, (29429/62500)⟩, ⟨478, true, (152777/1000000)⟩, ⟨169, true, (93743/500000)⟩, ⟨145, false, (73867/250000)⟩, ⟨134, false, (54389/62500)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 11, 40, 41, 50, 90, 89], ⟨456, true, (185439/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 84, 27, 17, 51, 91, 90], ⟨457, true, (4891/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 15, 96, 35, 66, 8], ⟨456, false, (135349/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 32, 96, 97, 98, 31], ⟨356, true, (173793/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 33, 97, 98, 100, 50, 8], ⟨468, true, (153557/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 34, 35, 93, 94, 92, 50], ⟨579, true, (33227/250000)⟩⟩, ⟨.polynomial 64, [92, 42], ⟨58, true, (707507/1000000)⟩⟩, ⟨.polynomial 0, [39, 91], ⟨89, true, (88863/125000)⟩⟩]
def state35 : List Endpoint := [⟨89, true, (88863/125000)⟩, ⟨58, true, (707507/1000000)⟩, ⟨579, true, (33227/250000)⟩, ⟨468, true, (153557/1000000)⟩, ⟨356, true, (173793/1000000)⟩, ⟨456, false, (135349/500000)⟩, ⟨457, true, (4891/40000)⟩, ⟨456, true, (185439/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨89, true, (88863/125000)⟩, ⟨58, true, (707507/1000000)⟩, ⟨579, true, (33227/250000)⟩, ⟨468, true, (153557/1000000)⟩, ⟨356, true, (173793/1000000)⟩, ⟨456, false, (135349/500000)⟩, ⟨457, true, (4891/40000)⟩, ⟨456, true, (185439/1000000)⟩, ⟨378, true, (185057/1000000)⟩, ⟨127, false, (491623/1000000)⟩, ⟨56, false, (29429/62500)⟩, ⟨478, true, (152777/1000000)⟩, ⟨169, true, (93743/500000)⟩, ⟨145, false, (73867/250000)⟩, ⟨689, true, (293657/1000000)⟩, ⟨469, true, (324469/1000000)⟩, ⟨137, true, (75557/250000)⟩, ⟨349, true, (120471/250000)⟩, ⟨258, true, (492581/1000000)⟩, ⟨247, true, (9121/31250)⟩, ⟨146, false, (52581/100000)⟩, ⟨125, false, (804163/1000000)⟩, ⟨239, true, (444891/1000000)⟩, ⟨56, true, (148527/500000)⟩, ⟨39, true, (64091/125000)⟩, ⟨69, true, (14319/50000)⟩, ⟨357, true, (5559/31250)⟩, ⟨167, true, (29057/250000)⟩, ⟨467, true, (6617/62500)⟩, ⟨568, true, (259201/1000000)⟩, ⟨346, true, (26859/125000)⟩, ⟨347, true, (263287/1000000)⟩, ⟨236, true, (5301/40000)⟩, ⟨149, true, (64901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 19, 20, 22, 23, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 41, 45, 50, 51, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 65, [67, 27], ⟨124, true, (358039/500000)⟩⟩, ⟨.polynomial 66, [63, 29], ⟨134, true, (352861/500000)⟩⟩, ⟨.polynomial 67, [79, 76, 5], ⟨48, true, (339557/1000000)⟩⟩, ⟨.polynomial 87, [35, 73, 7], ⟨235, true, (199659/500000)⟩⟩, ⟨.polynomial 69, [76, 74, 11], ⟨245, true, (371439/1000000)⟩⟩, ⟨.polynomial 70, [31, 65, 7], ⟨359, true, (100949/250000)⟩⟩, ⟨.polynomial 72, [69, 67, 18], ⟨139, true, (186743/500000)⟩⟩, ⟨.polynomial 73, [15, 67, 59], ⟨389, true, (371057/1000000)⟩⟩]
def state36 : List Endpoint := [⟨389, true, (371057/1000000)⟩, ⟨139, true, (186743/500000)⟩, ⟨359, true, (100949/250000)⟩, ⟨245, true, (371439/1000000)⟩, ⟨235, true, (199659/500000)⟩, ⟨48, true, (339557/1000000)⟩, ⟨134, true, (352861/500000)⟩, ⟨124, true, (358039/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 74, [65, 19, 62], ⟨148, true, (338777/1000000)⟩⟩, ⟨.polynomial 76, [64, 11, 62], ⟨569, true, (79727/250000)⟩⟩, ⟨.polynomial 88, [5, 43, 9, 68, 53], ⟨145, true, (65493/500000)⟩⟩, ⟨.polynomial 16, [9, 67, 4, 0, 50], ⟨149, true, (26139/200000)⟩⟩, ⟨.polynomial 77, [89, 82, 35, 84, 17], ⟨26, true, (26801/200000)⟩⟩, ⟨.polynomial 98, [85, 17, 83, 43, 18], ⟨236, true, (16691/125000)⟩⟩, ⟨.polynomial 79, [86, 43, 84, 17, 19], ⟨268, true, (28361/200000)⟩⟩, ⟨.polynomial 80, [87, 5, 85, 30, 20], ⟨269, true, (55259/250000)⟩⟩]
def state37 : List Endpoint := [⟨269, true, (55259/250000)⟩, ⟨268, true, (28361/200000)⟩, ⟨236, true, (16691/125000)⟩, ⟨26, true, (26801/200000)⟩, ⟨149, true, (26139/200000)⟩, ⟨145, true, (65493/500000)⟩, ⟨569, true, (79727/250000)⟩, ⟨148, true, (338777/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [47, 68, 76, 27, 53], ⟨479, true, (6397/50000)⟩⟩, ⟨.polynomial 81, [90, 42, 9, 4, 39, 91, 58], ⟨36, true, (134321/1000000)⟩⟩, ⟨.polynomial 89, [16, 87, 75, 14, 34, 13, 39], ⟨347, true, (267393/1000000)⟩⟩, ⟨.polynomial 90, [71, 89, 33, 88, 72, 37, 61], ⟨678, true, (6787/62500)⟩⟩, ⟨.polynomial 32, [18, 87, 77, 6, 36, 92, 60], ⟨126, true, (258331/1000000)⟩⟩, ⟨.polynomial 99, [16, 83, 27, 7, 90, 51, 65], ⟨356, true, (174721/1000000)⟩⟩, ⟨.polynomial 33, [21, 84, 79, 8, 41, 85, 31], ⟨346, true, (53983/250000)⟩⟩, ⟨.polynomial 100, [46, 83, 78, 47, 99, 84, 61], ⟨67, true, (223/2000)⟩⟩]
def state38 : List Endpoint := [⟨67, true, (223/2000)⟩, ⟨346, true, (53983/250000)⟩, ⟨356, true, (174721/1000000)⟩, ⟨126, true, (258331/1000000)⟩, ⟨678, true, (6787/62500)⟩, ⟨347, true, (267393/1000000)⟩, ⟨36, true, (134321/1000000)⟩, ⟨479, true, (6397/50000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 82, [47, 16, 98, 18, 25, 85, 73], ⟨568, true, (130267/500000)⟩⟩, ⟨.polynomial 91, [97, 85, 92, 42, 44, 86, 71], ⟨467, true, (107051/1000000)⟩⟩, ⟨.polynomial 83, [5, 86, 93, 19, 94, 87, 72], ⟨167, true, (116517/1000000)⟩⟩, ⟨.polynomial 84, [5, 84, 82, 25, 89, 16, 47], ⟨357, true, (178891/1000000)⟩⟩, ⟨.polynomial 36, [102, 30, 42, 104, 28, 83, 64], ⟨69, true, (8973/31250)⟩⟩, ⟨.polynomial 85, [24, 82, 99, 12, 101, 31, 34], ⟨279, true, (108613/500000)⟩⟩, ⟨.polynomial 92, [12, 1, 91], ⟨39, true, (514457/1000000)⟩⟩, ⟨.polynomial 41, [107, 7, 86], ⟨56, true, (119/400)⟩⟩]
def state39 : List Endpoint := [⟨56, true, (119/400)⟩, ⟨39, true, (514457/1000000)⟩, ⟨279, true, (108613/500000)⟩, ⟨69, true, (8973/31250)⟩, ⟨357, true, (178891/1000000)⟩, ⟨167, true, (116517/1000000)⟩, ⟨467, true, (107051/1000000)⟩, ⟨568, true, (130267/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨56, true, (119/400)⟩, ⟨39, true, (514457/1000000)⟩, ⟨279, true, (108613/500000)⟩, ⟨69, true, (8973/31250)⟩, ⟨357, true, (178891/1000000)⟩, ⟨167, true, (116517/1000000)⟩, ⟨467, true, (107051/1000000)⟩, ⟨568, true, (130267/500000)⟩, ⟨67, true, (223/2000)⟩, ⟨346, true, (53983/250000)⟩, ⟨356, true, (174721/1000000)⟩, ⟨126, true, (258331/1000000)⟩, ⟨678, true, (6787/62500)⟩, ⟨347, true, (267393/1000000)⟩, ⟨36, true, (134321/1000000)⟩, ⟨479, true, (6397/50000)⟩, ⟨269, true, (55259/250000)⟩, ⟨268, true, (28361/200000)⟩, ⟨236, true, (16691/125000)⟩, ⟨149, true, (26139/200000)⟩, ⟨145, true, (65493/500000)⟩, ⟨569, true, (79727/250000)⟩, ⟨148, true, (338777/1000000)⟩, ⟨389, true, (371057/1000000)⟩, ⟨139, true, (186743/500000)⟩, ⟨245, true, (371439/1000000)⟩, ⟨48, true, (339557/1000000)⟩, ⟨134, true, (352861/500000)⟩, ⟨579, true, (33227/250000)⟩, ⟨468, true, (153557/1000000)⟩, ⟨56, false, (29429/62500)⟩, ⟨145, false, (73867/250000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 29, 30, 34, 35, 42, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 43, [18, 68, 10], ⟨235, true, (401249/1000000)⟩⟩, ⟨.polynomial 93, [19, 17, 60], ⟨239, true, (111891/250000)⟩⟩, ⟨.polynomial 94, [27, 45, 33], ⟨125, false, (200131/250000)⟩⟩, ⟨.polynomial 95, [46, 73, 14], ⟨146, false, (131291/250000)⟩⟩, ⟨.polynomial 47, [74, 69, 10], ⟨247, true, (293051/1000000)⟩⟩, ⟨.polynomial 86, [73, 22, 12], ⟨258, true, (495339/1000000)⟩⟩, ⟨.polynomial 48, [73, 8, 34], ⟨259, true, (221567/500000)⟩⟩, ⟨.polynomial 96, [72, 24, 19], ⟨278, true, (343397/1000000)⟩⟩]
def state40 : List Endpoint := [⟨278, true, (343397/1000000)⟩, ⟨259, true, (221567/500000)⟩, ⟨258, true, (495339/1000000)⟩, ⟨247, true, (293051/1000000)⟩, ⟨146, false, (131291/250000)⟩, ⟨125, false, (200131/250000)⟩, ⟨239, true, (111891/250000)⟩, ⟨235, true, (401249/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [21, 66, 23], ⟨349, true, (488333/1000000)⟩⟩, ⟨.polynomial 50, [70, 69, 14], ⟨137, true, (302517/1000000)⟩⟩, ⟨.polynomial 53, [65, 16, 15], ⟨146, true, (39571/125000)⟩⟩, ⟨.polynomial 55, [17, 26, 62], ⟨469, true, (327991/1000000)⟩⟩, ⟨.polynomial 57, [24, 63, 62], ⟨689, true, (4603/15625)⟩⟩, ⟨.polynomial 58, [6, 62], ⟨59, true, (2809/15625)⟩⟩, ⟨.polynomial 59, [13, 47], ⟨234, true, (102121/500000)⟩⟩, ⟨.polynomial 61, [0], ⟨123, true, (102121/500000)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (102121/500000)⟩, ⟨234, true, (102121/500000)⟩, ⟨59, true, (2809/15625)⟩, ⟨689, true, (4603/15625)⟩, ⟨469, true, (327991/1000000)⟩, ⟨146, true, (39571/125000)⟩, ⟨137, true, (302517/1000000)⟩, ⟨349, true, (488333/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 62, [36], ⟨134, false, (434507/500000)⟩⟩, ⟨.polynomial 62, [44], ⟨145, false, (147139/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 28, 18, 32, 91, 42, 72], ⟨169, true, (94101/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 72, 27, 93, 45, 76, 48], ⟨478, true, (153657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [65, 7, 23, 92, 66, 6], ⟨56, false, (469827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 76, 87, 16, 64], ⟨127, false, (122611/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 77, 88, 17, 6, 5], ⟨137, false, (464587/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 38, 25, 18, 94, 86, 46], ⟨378, true, (92983/500000)⟩⟩]
def state42 : List Endpoint := [⟨378, true, (92983/500000)⟩, ⟨137, false, (464587/1000000)⟩, ⟨127, false, (122611/250000)⟩, ⟨56, false, (469827/1000000)⟩, ⟨478, true, (153657/1000000)⟩, ⟨169, true, (94101/500000)⟩, ⟨145, false, (147139/500000)⟩, ⟨134, false, (434507/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 11, 40, 41, 49, 81, 80], ⟨456, true, (23323/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [64, 75, 27, 17, 50, 82, 81], ⟨457, true, (122543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 15, 87, 35, 58, 8], ⟨456, false, (13517/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 32, 87, 88, 89, 31], ⟨356, true, (174733/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 33, 88, 89, 91, 50, 8], ⟨468, true, (154341/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [25, 34, 35, 84, 85, 83, 50], ⟨579, true, (26601/200000)⟩⟩, ⟨.polynomial 64, [83, 42], ⟨58, true, (354221/500000)⟩⟩, ⟨.polynomial 0, [39, 82], ⟨89, true, (14227/20000)⟩⟩]
def state43 : List Endpoint := [⟨89, true, (14227/20000)⟩, ⟨58, true, (354221/500000)⟩, ⟨579, true, (26601/200000)⟩, ⟨468, true, (154341/1000000)⟩, ⟨356, true, (174733/1000000)⟩, ⟨456, false, (13517/50000)⟩, ⟨457, true, (122543/1000000)⟩, ⟨456, true, (23323/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 65, [97, 37], ⟨124, true, (716367/1000000)⟩⟩, ⟨.polynomial 66, [93, 39], ⟨134, true, (706901/1000000)⟩⟩, ⟨.polynomial 67, [109, 106, 5], ⟨48, true, (340341/1000000)⟩⟩, ⟨.polynomial 87, [53, 103, 7], ⟨235, true, (401261/1000000)⟩⟩, ⟨.polynomial 69, [106, 104, 11], ⟨245, true, (46573/125000)⟩⟩, ⟨.polynomial 70, [41, 95, 7], ⟨359, true, (12653/31250)⟩⟩, ⟨.polynomial 72, [99, 97, 19], ⟨139, true, (187101/500000)⟩⟩, ⟨.polynomial 73, [15, 97, 89], ⟨389, true, (185983/500000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (185983/500000)⟩, ⟨139, true, (187101/500000)⟩, ⟨359, true, (12653/31250)⟩, ⟨245, true, (46573/125000)⟩, ⟨235, true, (401261/1000000)⟩, ⟨48, true, (340341/1000000)⟩, ⟨134, true, (706901/1000000)⟩, ⟨124, true, (716367/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨389, true, (185983/500000)⟩, ⟨139, true, (187101/500000)⟩, ⟨359, true, (12653/31250)⟩, ⟨245, true, (46573/125000)⟩, ⟨235, true, (401261/1000000)⟩, ⟨48, true, (340341/1000000)⟩, ⟨134, true, (706901/1000000)⟩, ⟨124, true, (716367/1000000)⟩, ⟨89, true, (14227/20000)⟩, ⟨58, true, (354221/500000)⟩, ⟨579, true, (26601/200000)⟩, ⟨468, true, (154341/1000000)⟩, ⟨356, true, (174733/1000000)⟩, ⟨456, false, (13517/50000)⟩, ⟨457, true, (122543/1000000)⟩, ⟨127, false, (122611/250000)⟩, ⟨56, false, (469827/1000000)⟩, ⟨478, true, (153657/1000000)⟩, ⟨145, false, (147139/500000)⟩, ⟨689, true, (4603/15625)⟩, ⟨469, true, (327991/1000000)⟩, ⟨137, true, (302517/1000000)⟩, ⟨349, true, (488333/1000000)⟩, ⟨258, true, (495339/1000000)⟩, ⟨247, true, (293051/1000000)⟩, ⟨146, false, (131291/250000)⟩, ⟨125, false, (200131/250000)⟩, ⟨239, true, (111891/250000)⟩, ⟨56, true, (119/400)⟩, ⟨39, true, (514457/1000000)⟩, ⟨69, true, (8973/31250)⟩, ⟨568, true, (130267/500000)⟩, ⟨346, true, (53983/250000)⟩, ⟨347, true, (267393/1000000)⟩, ⟨149, true, (26139/200000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 27, 28, 30, 31, 34, 35, 36, 37, 38, 40, 41, 43, 47, 49, 53, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [58, 17, 55], ⟨148, true, (339657/1000000)⟩⟩, ⟨.polynomial 76, [57, 11, 55], ⟨569, true, (63801/200000)⟩⟩, ⟨.polynomial 88, [5, 36, 9, 61, 46], ⟨145, true, (65783/500000)⟩⟩, ⟨.polynomial 16, [9, 60, 4, 0, 43], ⟨149, true, (65587/500000)⟩⟩, ⟨.polynomial 77, [81, 74, 32, 76, 17], ⟨26, true, (2099/15625)⟩⟩, ⟨.polynomial 98, [77, 17, 75, 37, 18], ⟨236, true, (134393/1000000)⟩⟩, ⟨.polynomial 79, [78, 37, 76, 17, 19], ⟨268, true, (142721/1000000)⟩⟩, ⟨.polynomial 80, [79, 5, 77, 27, 20], ⟨269, true, (222573/1000000)⟩⟩]
def state45 : List Endpoint := [⟨269, true, (222573/1000000)⟩, ⟨268, true, (142721/1000000)⟩, ⟨236, true, (134393/1000000)⟩, ⟨26, true, (2099/15625)⟩, ⟨149, true, (65587/500000)⟩, ⟨145, true, (65783/500000)⟩, ⟨569, true, (63801/200000)⟩, ⟨148, true, (339657/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 24, [41, 61, 69, 25, 46], ⟨479, true, (129473/1000000)⟩⟩, ⟨.polynomial 81, [82, 39, 9, 4, 36, 83, 51], ⟨36, true, (33741/250000)⟩⟩, ⟨.polynomial 89, [16, 79, 68, 14, 31, 13, 36], ⟨347, true, (134769/500000)⟩⟩, ⟨.polynomial 90, [64, 81, 30, 80, 65, 34, 54], ⟨678, true, (13631/125000)⟩⟩, ⟨.polynomial 32, [18, 79, 70, 6, 33, 84, 53], ⟨126, true, (258859/1000000)⟩⟩, ⟨.polynomial 99, [16, 76, 27, 7, 82, 45, 58], ⟨356, true, (21947/125000)⟩⟩, ⟨.polynomial 33, [21, 77, 72, 8, 38, 78, 29], ⟨346, true, (108447/500000)⟩⟩, ⟨.polynomial 100, [43, 76, 71, 44, 91, 77, 54], ⟨67, true, (111769/1000000)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (111769/1000000)⟩, ⟨346, true, (108447/500000)⟩, ⟨356, true, (21947/125000)⟩, ⟨126, true, (258859/1000000)⟩, ⟨678, true, (13631/125000)⟩, ⟨347, true, (134769/500000)⟩, ⟨36, true, (33741/250000)⟩, ⟨479, true, (129473/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 82, [44, 16, 90, 18, 25, 78, 66], ⟨568, true, (16331/62500)⟩⟩, ⟨.polynomial 91, [89, 78, 84, 39, 41, 79, 64], ⟨467, true, (107993/1000000)⟩⟩, ⟨.polynomial 83, [5, 79, 85, 19, 86, 80, 65], ⟨167, true, (116671/1000000)⟩⟩, ⟨.polynomial 84, [5, 77, 75, 25, 82, 16, 44], ⟨357, true, (89787/500000)⟩⟩, ⟨.polynomial 36, [94, 30, 39, 96, 28, 76, 57], ⟨69, true, (287509/1000000)⟩⟩, ⟨.polynomial 85, [24, 75, 91, 12, 93, 31, 34], ⟨279, true, (54617/250000)⟩⟩, ⟨.polynomial 92, [12, 1, 84], ⟨39, true, (515473/1000000)⟩⟩, ⟨.polynomial 41, [99, 7, 79], ⟨56, true, (297769/1000000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (297769/1000000)⟩, ⟨39, true, (515473/1000000)⟩, ⟨279, true, (54617/250000)⟩, ⟨69, true, (287509/1000000)⟩, ⟨357, true, (89787/500000)⟩, ⟨167, true, (116671/1000000)⟩, ⟨467, true, (107993/1000000)⟩, ⟨568, true, (16331/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 43, [18, 94, 10], ⟨235, true, (402969/1000000)⟩⟩, ⟨.polynomial 93, [19, 17, 87], ⟨239, true, (224983/500000)⟩⟩, ⟨.polynomial 94, [29, 72, 44], ⟨125, false, (798189/1000000)⟩⟩, ⟨.polynomial 95, [73, 99, 14], ⟨146, false, (131159/250000)⟩⟩, ⟨.polynomial 47, [100, 95, 10], ⟨247, true, (293993/1000000)⟩⟩, ⟨.polynomial 86, [99, 22, 12], ⟨258, true, (497017/1000000)⟩⟩, ⟨.polynomial 48, [99, 8, 40], ⟨259, true, (444473/1000000)⟩⟩, ⟨.polynomial 96, [98, 24, 19], ⟨278, true, (344769/1000000)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (344769/1000000)⟩, ⟨259, true, (444473/1000000)⟩, ⟨258, true, (497017/1000000)⟩, ⟨247, true, (293993/1000000)⟩, ⟨146, false, (131159/250000)⟩, ⟨125, false, (798189/1000000)⟩, ⟨239, true, (224983/500000)⟩, ⟨235, true, (402969/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 97, [21, 93, 23], ⟨349, true, (492011/1000000)⟩⟩, ⟨.polynomial 50, [97, 96, 14], ⟨137, true, (302671/1000000)⟩⟩, ⟨.polynomial 53, [92, 16, 15], ⟨146, true, (9927/31250)⟩⟩, ⟨.polynomial 55, [17, 26, 89], ⟨469, true, (165233/500000)⟩⟩, ⟨.polynomial 57, [24, 90, 89], ⟨689, true, (36881/125000)⟩⟩, ⟨.polynomial 58, [6, 89], ⟨59, true, (180319/1000000)⟩⟩, ⟨.polynomial 59, [13, 74], ⟨234, true, (205117/1000000)⟩⟩, ⟨.polynomial 61, [0], ⟨123, true, (205117/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (205117/1000000)⟩, ⟨234, true, (205117/1000000)⟩, ⟨59, true, (180319/1000000)⟩, ⟨689, true, (36881/125000)⟩, ⟨469, true, (165233/500000)⟩, ⟨146, true, (9927/31250)⟩, ⟨137, true, (302671/1000000)⟩, ⟨349, true, (492011/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨123, true, (205117/1000000)⟩, ⟨59, true, (180319/1000000)⟩, ⟨689, true, (36881/125000)⟩, ⟨469, true, (165233/500000)⟩, ⟨146, true, (9927/31250)⟩, ⟨137, true, (302671/1000000)⟩, ⟨349, true, (492011/1000000)⟩, ⟨278, true, (344769/1000000)⟩, ⟨258, true, (497017/1000000)⟩, ⟨247, true, (293993/1000000)⟩, ⟨146, false, (131159/250000)⟩, ⟨125, false, (798189/1000000)⟩, ⟨239, true, (224983/500000)⟩, ⟨235, true, (402969/1000000)⟩, ⟨56, true, (297769/1000000)⟩, ⟨39, true, (515473/1000000)⟩, ⟨279, true, (54617/250000)⟩, ⟨69, true, (287509/1000000)⟩, ⟨357, true, (89787/500000)⟩, ⟨167, true, (116671/1000000)⟩, ⟨467, true, (107993/1000000)⟩, ⟨568, true, (16331/62500)⟩, ⟨67, true, (111769/1000000)⟩, ⟨346, true, (108447/500000)⟩, ⟨356, true, (21947/125000)⟩, ⟨678, true, (13631/125000)⟩, ⟨347, true, (134769/500000)⟩, ⟨36, true, (33741/250000)⟩, ⟨479, true, (129473/1000000)⟩, ⟨269, true, (222573/1000000)⟩, ⟨268, true, (142721/1000000)⟩, ⟨149, true, (65587/500000)⟩, ⟨145, true, (65783/500000)⟩, ⟨569, true, (63801/200000)⟩, ⟨148, true, (339657/1000000)⟩, ⟨389, true, (185983/500000)⟩, ⟨139, true, (187101/500000)⟩, ⟨245, true, (46573/125000)⟩, ⟨48, true, (340341/1000000)⟩, ⟨134, true, (706901/1000000)⟩, ⟨468, true, (154341/1000000)⟩, ⟨56, false, (469827/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 43, 45, 46, 51, 56, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 62, [32], ⟨134, false, (434217/500000)⟩⟩, ⟨.polynomial 62, [40], ⟨145, false, (293099/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 26, 16, 29, 84, 38, 66], ⟨169, true, (47133/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [44, 66, 25, 86, 41, 70, 43], ⟨478, true, (77051/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [59, 6, 21, 85, 60, 5], ⟨56, false, (234657/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [58, 70, 80, 14, 58], ⟨127, false, (244751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [59, 71, 81, 15, 6, 5], ⟨137, false, (115809/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 35, 23, 16, 87, 79, 42], ⟨378, true, (18657/100000)⟩⟩]
def state50 : List Endpoint := [⟨378, true, (18657/100000)⟩, ⟨137, false, (115809/250000)⟩, ⟨127, false, (244751/500000)⟩, ⟨56, false, (234657/500000)⟩, ⟨478, true, (77051/500000)⟩, ⟨169, true, (47133/250000)⟩, ⟨145, false, (293099/1000000)⟩, ⟨134, false, (434217/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [57, 10, 37, 38, 45, 75, 74], ⟨456, true, (93557/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [58, 69, 25, 16, 46, 76, 75], ⟨457, true, (24533/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 14, 81, 33, 52, 8], ⟨456, false, (270009/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 30, 81, 82, 83, 45, 7], ⟨468, true, (77393/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 31, 32, 77, 78, 76, 45], ⟨579, true, (66531/500000)⟩⟩, ⟨.polynomial 64, [76, 38], ⟨58, true, (354449/500000)⟩⟩, ⟨.polynomial 0, [36, 75], ⟨89, true, (711619/1000000)⟩⟩, ⟨.polynomial 65, [89, 34], ⟨124, true, (716521/1000000)⟩⟩]
def state51 : List Endpoint := [⟨124, true, (716521/1000000)⟩, ⟨89, true, (711619/1000000)⟩, ⟨58, true, (354449/500000)⟩, ⟨579, true, (66531/500000)⟩, ⟨468, true, (77393/500000)⟩, ⟨456, false, (270009/1000000)⟩, ⟨457, true, (24533/200000)⟩, ⟨456, true, (93557/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [86, 36], ⟨134, true, (707843/1000000)⟩⟩, ⟨.polynomial 67, [101, 98, 5], ⟨48, true, (170393/500000)⟩⟩, ⟨.polynomial 69, [97, 95, 9], ⟨245, true, (186557/500000)⟩⟩, ⟨.polynomial 70, [37, 87, 6], ⟨359, true, (101409/250000)⟩⟩, ⟨.polynomial 72, [91, 89, 17], ⟨139, true, (93633/250000)⟩⟩, ⟨.polynomial 73, [13, 89, 81], ⟨389, true, (37257/100000)⟩⟩, ⟨.polynomial 74, [87, 18, 84], ⟨148, true, (170051/500000)⟩⟩, ⟨.polynomial 76, [86, 10, 84], ⟨569, true, (159531/500000)⟩⟩]
def state52 : List Endpoint := [⟨569, true, (159531/500000)⟩, ⟨148, true, (170051/500000)⟩, ⟨389, true, (37257/100000)⟩, ⟨139, true, (93633/250000)⟩, ⟨359, true, (101409/250000)⟩, ⟨245, true, (186557/500000)⟩, ⟨48, true, (170393/500000)⟩, ⟨134, true, (707843/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 88, [5, 55, 8, 90, 75], ⟨145, true, (26373/200000)⟩⟩, ⟨.polynomial 16, [8, 89, 4, 0, 72], ⟨149, true, (32863/250000)⟩⟩, ⟨.polynomial 77, [110, 103, 40, 105, 15], ⟨26, true, (134593/1000000)⟩⟩, ⟨.polynomial 98, [106, 51, 104, 50, 16], ⟨236, true, (135179/1000000)⟩⟩, ⟨.polynomial 79, [107, 49, 105, 16, 17], ⟨268, true, (8957/62500)⟩⟩, ⟨.polynomial 80, [108, 5, 106, 32, 18], ⟨269, true, (111859/500000)⟩⟩, ⟨.polynomial 24, [56, 90, 98, 26, 75], ⟨479, true, (130269/1000000)⟩⟩, ⟨.polynomial 81, [111, 48, 9, 4, 43, 112, 80], ⟨36, true, (6773/50000)⟩⟩]
def state53 : List Endpoint := [⟨36, true, (6773/50000)⟩, ⟨479, true, (130269/1000000)⟩, ⟨269, true, (111859/500000)⟩, ⟨268, true, (8957/62500)⟩, ⟨236, true, (135179/1000000)⟩, ⟨26, true, (134593/1000000)⟩, ⟨149, true, (32863/250000)⟩, ⟨145, true, (26373/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨36, true, (6773/50000)⟩, ⟨479, true, (130269/1000000)⟩, ⟨269, true, (111859/500000)⟩, ⟨268, true, (8957/62500)⟩, ⟨236, true, (135179/1000000)⟩, ⟨149, true, (32863/250000)⟩, ⟨145, true, (26373/200000)⟩, ⟨569, true, (159531/500000)⟩, ⟨148, true, (170051/500000)⟩, ⟨389, true, (37257/100000)⟩, ⟨139, true, (93633/250000)⟩, ⟨359, true, (101409/250000)⟩, ⟨245, true, (186557/500000)⟩, ⟨48, true, (170393/500000)⟩, ⟨134, true, (707843/1000000)⟩, ⟨124, true, (716521/1000000)⟩, ⟨89, true, (711619/1000000)⟩, ⟨58, true, (354449/500000)⟩, ⟨579, true, (66531/500000)⟩, ⟨468, true, (77393/500000)⟩, ⟨456, false, (270009/1000000)⟩, ⟨457, true, (24533/200000)⟩, ⟨127, false, (244751/500000)⟩, ⟨56, false, (234657/500000)⟩, ⟨145, false, (293099/1000000)⟩, ⟨689, true, (36881/125000)⟩, ⟨137, true, (302671/1000000)⟩, ⟨349, true, (492011/1000000)⟩, ⟨258, true, (497017/1000000)⟩, ⟨247, true, (293993/1000000)⟩, ⟨146, false, (131159/250000)⟩, ⟨125, false, (798189/1000000)⟩, ⟨235, true, (402969/1000000)⟩, ⟨56, true, (297769/1000000)⟩, ⟨39, true, (515473/1000000)⟩, ⟨346, true, (108447/500000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 30, 34, 37, 38, 40, 41, 42, 43, 45, 46, 47, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 89, [14, 70, 59, 32, 26, 12, 31], ⟨347, true, (67727/250000)⟩⟩, ⟨.polynomial 90, [55, 72, 26, 71, 56, 29, 45], ⟨678, true, (1708/15625)⟩⟩, ⟨.polynomial 32, [16, 70, 61, 6, 28, 75, 44], ⟨126, true, (51857/200000)⟩⟩, ⟨.polynomial 99, [15, 67, 24, 7, 73, 38, 49], ⟨356, true, (44049/250000)⟩⟩, ⟨.polynomial 33, [19, 68, 63, 8, 33, 69, 26], ⟨346, true, (217669/1000000)⟩⟩, ⟨.polynomial 100, [38, 67, 62, 39, 82, 68, 45], ⟨67, true, (13991/125000)⟩⟩, ⟨.polynomial 82, [39, 15, 81, 17, 23, 69, 57], ⟨568, true, (261773/1000000)⟩⟩, ⟨.polynomial 91, [80, 69, 75, 34, 36, 70, 55], ⟨467, true, (108563/1000000)⟩⟩]
def state54 : List Endpoint := [⟨467, true, (108563/1000000)⟩, ⟨568, true, (261773/1000000)⟩, ⟨67, true, (13991/125000)⟩, ⟨346, true, (217669/1000000)⟩, ⟨356, true, (44049/250000)⟩, ⟨126, true, (51857/200000)⟩, ⟨678, true, (1708/15625)⟩, ⟨347, true, (67727/250000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [5, 70, 76, 18, 77, 71, 56], ⟨167, true, (29191/250000)⟩⟩, ⟨.polynomial 84, [5, 68, 66, 23, 73, 15, 39], ⟨357, true, (45021/250000)⟩⟩, ⟨.polynomial 36, [85, 28, 35, 87, 26, 67, 48], ⟨69, true, (287707/1000000)⟩⟩, ⟨.polynomial 85, [23, 66, 82, 12, 84, 29, 31], ⟨279, true, (54803/250000)⟩⟩, ⟨.polynomial 92, [12, 1, 75], ⟨39, true, (516167/1000000)⟩⟩, ⟨.polynomial 41, [90, 7, 70], ⟨56, true, (37241/125000)⟩⟩, ⟨.polynomial 43, [18, 85, 10], ⟨235, true, (647/1600)⟩⟩, ⟨.polynomial 93, [19, 17, 78], ⟨239, true, (451897/1000000)⟩⟩]
def state55 : List Endpoint := [⟨239, true, (451897/1000000)⟩, ⟨235, true, (647/1600)⟩, ⟨56, true, (37241/125000)⟩, ⟨39, true, (516167/1000000)⟩, ⟨279, true, (54803/250000)⟩, ⟨69, true, (287707/1000000)⟩, ⟨357, true, (45021/250000)⟩, ⟨167, true, (29191/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 94, [28, 63, 40], ⟨125, false, (2489/3125)⟩⟩, ⟨.polynomial 95, [64, 90, 14], ⟨146, false, (52421/100000)⟩⟩, ⟨.polynomial 47, [91, 86, 10], ⟨247, true, (294563/1000000)⟩⟩, ⟨.polynomial 86, [90, 22, 12], ⟨258, true, (99617/200000)⟩⟩, ⟨.polynomial 48, [90, 8, 38], ⟨259, true, (222637/500000)⟩⟩, ⟨.polynomial 96, [89, 24, 19], ⟨278, true, (43203/125000)⟩⟩, ⟨.polynomial 97, [21, 84, 23], ⟨349, true, (494177/1000000)⟩⟩, ⟨.polynomial 50, [88, 87, 14], ⟨137, true, (75691/250000)⟩⟩]
def state56 : List Endpoint := [⟨137, true, (75691/250000)⟩, ⟨349, true, (494177/1000000)⟩, ⟨278, true, (43203/125000)⟩, ⟨259, true, (222637/500000)⟩, ⟨258, true, (99617/200000)⟩, ⟨247, true, (294563/1000000)⟩, ⟨146, false, (52421/100000)⟩, ⟨125, false, (2489/3125)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 53, [83, 16, 15], ⟨146, true, (318327/1000000)⟩⟩, ⟨.polynomial 55, [17, 26, 80], ⟨469, true, (41479/125000)⟩⟩, ⟨.polynomial 57, [24, 81, 80], ⟨689, true, (18457/62500)⟩⟩, ⟨.polynomial 58, [6, 80], ⟨59, true, (45161/250000)⟩⟩, ⟨.polynomial 59, [13, 65], ⟨234, true, (205833/1000000)⟩⟩, ⟨.polynomial 61, [0], ⟨123, true, (205833/1000000)⟩⟩, ⟨.polynomial 62, [36], ⟨134, false, (173627/200000)⟩⟩, ⟨.polynomial 62, [45], ⟨145, false, (292157/1000000)⟩⟩]
def state57 : List Endpoint := [⟨145, false, (292157/1000000)⟩, ⟨134, false, (173627/200000)⟩, ⟨123, true, (205833/1000000)⟩, ⟨234, true, (205833/1000000)⟩, ⟨59, true, (45161/250000)⟩, ⟨689, true, (18457/62500)⟩, ⟨469, true, (41479/125000)⟩, ⟨146, true, (318327/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 28, 18, 32, 108, 42, 90], ⟨169, true, (37739/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [56, 90, 27, 110, 46, 94, 52], ⟨478, true, (30869/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [83, 7, 23, 109, 84, 6], ⟨56, false, (93803/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [82, 94, 104, 16, 82], ⟨127, false, (122233/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [83, 95, 105, 17, 6, 5], ⟨137, false, (462429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [82, 38, 25, 18, 111, 103, 46], ⟨378, true, (93477/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 11, 40, 41, 50, 99, 98], ⟨456, true, (187377/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [82, 93, 27, 17, 51, 100, 99], ⟨457, true, (122721/1000000)⟩⟩]
def state58 : List Endpoint := [⟨457, true, (122721/1000000)⟩, ⟨456, true, (187377/1000000)⟩, ⟨378, true, (93477/500000)⟩, ⟨137, false, (462429/1000000)⟩, ⟨127, false, (122233/250000)⟩, ⟨56, false, (93803/200000)⟩, ⟨478, true, (30869/200000)⟩, ⟨169, true, (37739/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨457, true, (122721/1000000)⟩, ⟨456, true, (187377/1000000)⟩, ⟨378, true, (93477/500000)⟩, ⟨137, false, (462429/1000000)⟩, ⟨127, false, (122233/250000)⟩, ⟨56, false, (93803/200000)⟩, ⟨478, true, (30869/200000)⟩, ⟨169, true, (37739/200000)⟩, ⟨145, false, (292157/1000000)⟩, ⟨134, false, (173627/200000)⟩, ⟨689, true, (18457/62500)⟩, ⟨469, true, (41479/125000)⟩, ⟨146, true, (318327/1000000)⟩, ⟨137, true, (75691/250000)⟩, ⟨349, true, (494177/1000000)⟩, ⟨258, true, (99617/200000)⟩, ⟨247, true, (294563/1000000)⟩, ⟨146, false, (52421/100000)⟩, ⟨125, false, (2489/3125)⟩, ⟨239, true, (451897/1000000)⟩, ⟨235, true, (647/1600)⟩, ⟨56, true, (37241/125000)⟩, ⟨39, true, (516167/1000000)⟩, ⟨69, true, (287707/1000000)⟩, ⟨357, true, (45021/250000)⟩, ⟨167, true, (29191/250000)⟩, ⟨467, true, (108563/1000000)⟩, ⟨568, true, (261773/1000000)⟩, ⟨67, true, (13991/125000)⟩, ⟨346, true, (217669/1000000)⟩, ⟨356, true, (44049/250000)⟩, ⟨678, true, (1708/15625)⟩, ⟨347, true, (67727/250000)⟩, ⟨149, true, (32863/250000)⟩, ⟨569, true, (159531/500000)⟩, ⟨148, true, (170051/500000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨578, false, (5802580931/15750250000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (203574481373121/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (322785067/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 45, 47, 48, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 12, 65, 29, 36, 8], ⟨456, false, (269749/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 26, 65, 66, 67, 36, 7], ⟨468, true, (19379/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [19, 27, 28, 61, 62, 60, 36], ⟨579, true, (26621/200000)⟩⟩, ⟨.polynomial 64, [60, 34], ⟨58, true, (354581/500000)⟩⟩, ⟨.polynomial 0, [32, 59], ⟨89, true, (355889/500000)⟩⟩, ⟨.polynomial 65, [73, 30], ⟨124, true, (358307/500000)⟩⟩, ⟨.polynomial 66, [70, 32], ⟨134, true, (708413/1000000)⟩⟩, ⟨.polynomial 67, [85, 82, 5], ⟨48, true, (42629/125000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (42629/125000)⟩, ⟨134, true, (708413/1000000)⟩, ⟨124, true, (358307/500000)⟩, ⟨89, true, (355889/500000)⟩, ⟨58, true, (354581/500000)⟩, ⟨579, true, (26621/200000)⟩, ⟨468, true, (19379/125000)⟩, ⟨456, false, (269749/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 69, [81, 79, 9], ⟨245, true, (373377/1000000)⟩⟩, ⟨.polynomial 70, [33, 71, 6], ⟨359, true, (406189/1000000)⟩⟩, ⟨.polynomial 72, [75, 73, 17], ⟨139, true, (74939/200000)⟩⟩, ⟨.polynomial 73, [13, 73, 65], ⟨389, true, (186477/500000)⟩⟩, ⟨.polynomial 74, [71, 18, 68], ⟨148, true, (68069/200000)⟩⟩, ⟨.polynomial 76, [70, 10, 68], ⟨569, true, (63821/200000)⟩⟩, ⟨.polynomial 88, [5, 47, 8, 74, 59], ⟨145, true, (132033/1000000)⟩⟩, ⟨.polynomial 16, [8, 73, 4, 0, 56], ⟨149, true, (131609/1000000)⟩⟩]
def state60 : List Endpoint := [⟨149, true, (131609/1000000)⟩, ⟨145, true, (132033/1000000)⟩, ⟨569, true, (63821/200000)⟩, ⟨148, true, (68069/200000)⟩, ⟨389, true, (186477/500000)⟩, ⟨139, true, (74939/200000)⟩, ⟨359, true, (406189/1000000)⟩, ⟨245, true, (373377/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 77, [94, 87, 37, 89, 15], ⟨26, true, (67389/500000)⟩⟩, ⟨.polynomial 98, [90, 47, 88, 46, 16], ⟨236, true, (13579/100000)⟩⟩, ⟨.polynomial 79, [91, 45, 89, 16, 17], ⟨268, true, (143699/1000000)⟩⟩, ⟨.polynomial 80, [92, 5, 90, 30, 18], ⟨269, true, (11221/50000)⟩⟩, ⟨.polynomial 24, [52, 74, 82, 26, 59], ⟨479, true, (26153/200000)⟩⟩, ⟨.polynomial 81, [95, 44, 9, 4, 40, 96, 64], ⟨36, true, (8489/62500)⟩⟩, ⟨.polynomial 89, [15, 92, 81, 42, 35, 13, 40], ⟨347, true, (33983/125000)⟩⟩, ⟨.polynomial 90, [77, 94, 33, 93, 78, 38, 67], ⟨678, true, (109477/1000000)⟩⟩]
def state61 : List Endpoint := [⟨678, true, (109477/1000000)⟩, ⟨347, true, (33983/125000)⟩, ⟨36, true, (8489/62500)⟩, ⟨479, true, (26153/200000)⟩, ⟨269, true, (11221/50000)⟩, ⟨268, true, (143699/1000000)⟩, ⟨236, true, (13579/100000)⟩, ⟨26, true, (67389/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 32, [17, 92, 83, 6, 37, 97, 66], ⟨126, true, (259573/1000000)⟩⟩, ⟨.polynomial 99, [16, 89, 25, 7, 95, 54, 71], ⟨356, true, (88319/500000)⟩⟩, ⟨.polynomial 33, [20, 90, 85, 8, 42, 91, 30], ⟨346, true, (43633/200000)⟩⟩, ⟨.polynomial 100, [48, 89, 84, 49, 104, 90, 67], ⟨67, true, (112033/1000000)⟩⟩, ⟨.polynomial 82, [49, 16, 103, 18, 24, 91, 79], ⟨568, true, (131039/500000)⟩⟩, ⟨.polynomial 91, [102, 91, 97, 43, 45, 92, 77], ⟨467, true, (108901/1000000)⟩⟩, ⟨.polynomial 83, [5, 92, 98, 19, 99, 93, 78], ⟨167, true, (5841/50000)⟩⟩, ⟨.polynomial 36, [106, 28, 41, 108, 26, 88, 69], ⟨69, true, (17989/62500)⟩⟩]
def state62 : List Endpoint := [⟨69, true, (17989/62500)⟩, ⟨167, true, (5841/50000)⟩, ⟨467, true, (108901/1000000)⟩, ⟨568, true, (131039/500000)⟩, ⟨67, true, (112033/1000000)⟩, ⟨346, true, (43633/200000)⟩, ⟨356, true, (88319/500000)⟩, ⟨126, true, (259573/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨69, true, (17989/62500)⟩, ⟨167, true, (5841/50000)⟩, ⟨467, true, (108901/1000000)⟩, ⟨568, true, (131039/500000)⟩, ⟨67, true, (112033/1000000)⟩, ⟨346, true, (43633/200000)⟩, ⟨356, true, (88319/500000)⟩, ⟨126, true, (259573/1000000)⟩, ⟨678, true, (109477/1000000)⟩, ⟨347, true, (33983/125000)⟩, ⟨36, true, (8489/62500)⟩, ⟨479, true, (26153/200000)⟩, ⟨269, true, (11221/50000)⟩, ⟨268, true, (143699/1000000)⟩, ⟨236, true, (13579/100000)⟩, ⟨149, true, (131609/1000000)⟩, ⟨145, true, (132033/1000000)⟩, ⟨569, true, (63821/200000)⟩, ⟨148, true, (68069/200000)⟩, ⟨389, true, (186477/500000)⟩, ⟨139, true, (74939/200000)⟩, ⟨245, true, (373377/1000000)⟩, ⟨48, true, (42629/125000)⟩, ⟨134, true, (708413/1000000)⟩, ⟨579, true, (26621/200000)⟩, ⟨468, true, (19379/125000)⟩, ⟨456, false, (269749/1000000)⟩, ⟨56, false, (93803/200000)⟩, ⟨145, false, (292157/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (502277/1000000)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (30520372796923/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 29, 30, 31, 37, 40, 68, 69, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 85, [21, 44, 59, 11, 61, 24, 26], ⟨279, true, (2197/10000)⟩⟩, ⟨.polynomial 92, [11, 1, 52], ⟨39, true, (64581/125000)⟩⟩, ⟨.polynomial 41, [67, 6, 47], ⟨56, true, (298033/1000000)⟩⟩, ⟨.polynomial 43, [17, 62, 9], ⟨235, true, (101357/250000)⟩⟩, ⟨.polynomial 94, [25, 41, 32], ⟨125, false, (31811/40000)⟩⟩, ⟨.polynomial 95, [42, 66, 12], ⟨146, false, (261961/500000)⟩⟩, ⟨.polynomial 47, [67, 62, 8], ⟨247, true, (294901/1000000)⟩⟩, ⟨.polynomial 86, [66, 20, 10], ⟨258, true, (498777/1000000)⟩⟩]
def state63 : List Endpoint := [⟨258, true, (498777/1000000)⟩, ⟨247, true, (294901/1000000)⟩, ⟨146, false, (261961/500000)⟩, ⟨125, false, (31811/40000)⟩, ⟨235, true, (101357/250000)⟩, ⟨56, true, (298033/1000000)⟩, ⟨39, true, (64581/125000)⟩, ⟨279, true, (2197/10000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 48, [66, 7, 32], ⟨259, true, (89161/200000)⟩⟩, ⟨.polynomial 97, [18, 59, 20], ⟨349, true, (495629/1000000)⟩⟩, ⟨.polynomial 50, [63, 62, 11], ⟨137, true, (15141/50000)⟩⟩, ⟨.polynomial 53, [58, 13, 12], ⟨146, true, (318721/1000000)⟩⟩, ⟨.polynomial 55, [14, 23, 56], ⟨469, true, (166333/500000)⟩⟩, ⟨.polynomial 57, [21, 57, 56], ⟨689, true, (295477/1000000)⟩⟩, ⟨.polynomial 58, [5, 56], ⟨59, true, (9043/50000)⟩⟩, ⟨.polynomial 59, [11, 45], ⟨234, true, (206369/1000000)⟩⟩]
def state64 : List Endpoint := [⟨234, true, (206369/1000000)⟩, ⟨59, true, (9043/50000)⟩, ⟨689, true, (295477/1000000)⟩, ⟨469, true, (166333/500000)⟩, ⟨146, true, (318721/1000000)⟩, ⟨137, true, (15141/50000)⟩, ⟨349, true, (495629/1000000)⟩, ⟨259, true, (89161/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 61, [0], ⟨123, true, (206369/1000000)⟩⟩, ⟨.polynomial 62, [33], ⟨134, false, (867967/1000000)⟩⟩, ⟨.polynomial 62, [41], ⟨145, false, (291587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 25, 16, 29, 83, 39, 65], ⟨169, true, (11799/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [47, 65, 24, 85, 42, 69, 45], ⟨478, true, (154481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [60, 7, 21, 84, 61, 6], ⟨56, false, (468827/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [59, 69, 79, 15, 59], ⟨127, false, (244297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [60, 70, 80, 16, 6, 5], ⟨137, false, (57743/125000)⟩⟩]
def state65 : List Endpoint := [⟨137, false, (57743/125000)⟩, ⟨127, false, (244297/500000)⟩, ⟨56, false, (468827/1000000)⟩, ⟨478, true, (154481/1000000)⟩, ⟨169, true, (11799/62500)⟩, ⟨145, false, (291587/1000000)⟩, ⟨134, false, (867967/1000000)⟩, ⟨123, true, (206369/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 35, 23, 17, 86, 78, 43], ⟨378, true, (187191/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [59, 11, 37, 38, 46, 74, 73], ⟨456, true, (93759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 14, 79, 31, 55, 7], ⟨456, false, (269591/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [3, 28, 79, 80, 81, 45, 6], ⟨468, true, (155173/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [22, 29, 30, 75, 76, 74, 45], ⟨579, true, (26627/200000)⟩⟩, ⟨.polynomial 65, [85, 30], ⟨124, true, (71667/100000)⟩⟩, ⟨.polynomial 66, [82, 32], ⟨134, true, (708751/1000000)⟩⟩, ⟨.polynomial 67, [97, 94, 3], ⟨48, true, (341173/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (341173/1000000)⟩, ⟨134, true, (708751/1000000)⟩, ⟨124, true, (71667/100000)⟩, ⟨579, true, (26627/200000)⟩, ⟨468, true, (155173/1000000)⟩, ⟨456, false, (269591/1000000)⟩, ⟨456, true, (93759/500000)⟩, ⟨378, true, (187191/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨48, true, (341173/1000000)⟩, ⟨134, true, (708751/1000000)⟩, ⟨124, true, (71667/100000)⟩, ⟨579, true, (26627/200000)⟩, ⟨468, true, (155173/1000000)⟩, ⟨456, false, (269591/1000000)⟩, ⟨456, true, (93759/500000)⟩, ⟨378, true, (187191/1000000)⟩, ⟨127, false, (244297/500000)⟩, ⟨56, false, (468827/1000000)⟩, ⟨478, true, (154481/1000000)⟩, ⟨169, true, (11799/62500)⟩, ⟨689, true, (295477/1000000)⟩, ⟨469, true, (166333/500000)⟩, ⟨137, true, (15141/50000)⟩, ⟨349, true, (495629/1000000)⟩, ⟨258, true, (498777/1000000)⟩, ⟨247, true, (294901/1000000)⟩, ⟨125, false, (31811/40000)⟩, ⟨235, true, (101357/250000)⟩, ⟨56, true, (298033/1000000)⟩, ⟨39, true, (64581/125000)⟩, ⟨568, true, (131039/500000)⟩, ⟨346, true, (43633/200000)⟩, ⟨356, true, (88319/500000)⟩, ⟨347, true, (33983/125000)⟩, ⟨149, true, (131609/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨347, false, (258892909/630010000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (124633722899/400000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 18, 19, 21, 22, 24, 25, 27, 28, 29, 30, 35, 37, 38, 41, 47, 61, 63, 64, 65, 66, 67, 68, 69, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 69, [54, 52, 6], ⟨245, true, (186759/500000)⟩⟩, ⟨.polynomial 72, [47, 45, 12], ⟨139, true, (5856/15625)⟩⟩, ⟨.polynomial 73, [9, 45, 38], ⟨389, true, (373191/1000000)⟩⟩, ⟨.polynomial 76, [41, 6, 40], ⟨569, true, (63827/200000)⟩⟩, ⟨.polynomial 88, [3, 30, 6, 45, 37], ⟨145, true, (132127/1000000)⟩⟩, ⟨.polynomial 98, [59, 29, 57, 28, 10], ⟨236, true, (68097/500000)⟩⟩, ⟨.polynomial 79, [60, 28, 58, 10, 11], ⟨268, true, (143937/1000000)⟩⟩, ⟨.polynomial 80, [61, 3, 59, 20, 12], ⟨269, true, (224849/1000000)⟩⟩]
def state67 : List Endpoint := [⟨269, true, (224849/1000000)⟩, ⟨268, true, (143937/1000000)⟩, ⟨236, true, (68097/500000)⟩, ⟨145, true, (132127/1000000)⟩, ⟨569, true, (63827/200000)⟩, ⟨389, true, (373191/1000000)⟩, ⟨139, true, (5856/15625)⟩, ⟨245, true, (186759/500000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 24, [33, 44, 51, 18, 36], ⟨479, true, (131101/1000000)⟩⟩, ⟨.polynomial 89, [10, 60, 49, 28, 23, 8, 27], ⟨347, true, (136259/500000)⟩⟩, ⟨.polynomial 90, [46, 62, 22, 61, 47, 26, 42], ⟨678, true, (54791/500000)⟩⟩, ⟨.polynomial 32, [12, 60, 51, 5, 25, 65, 41], ⟨126, true, (129877/500000)⟩⟩, ⟨.polynomial 33, [14, 57, 52, 6, 29, 58, 20], ⟨346, true, (218467/1000000)⟩⟩, ⟨.polynomial 100, [33, 56, 51, 34, 69, 57, 42], ⟨67, true, (22421/200000)⟩⟩, ⟨.polynomial 91, [68, 57, 63, 29, 31, 58, 49], ⟨467, true, (54561/500000)⟩⟩, ⟨.polynomial 83, [3, 58, 64, 13, 65, 59, 50], ⟨167, true, (116853/1000000)⟩⟩]
def state68 : List Endpoint := [⟨167, true, (116853/1000000)⟩, ⟨467, true, (54561/500000)⟩, ⟨67, true, (22421/200000)⟩, ⟨346, true, (218467/1000000)⟩, ⟨126, true, (129877/500000)⟩, ⟨678, true, (54791/500000)⟩, ⟨347, true, (136259/500000)⟩, ⟨479, true, (131101/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 85, [15, 53, 68, 7, 70, 19, 21], ⟨279, true, (55001/250000)⟩⟩, ⟨.polynomial 95, [51, 71, 5], ⟨146, false, (523741/1000000)⟩⟩, ⟨.polynomial 47, [72, 67, 3], ⟨247, true, (147561/500000)⟩⟩, ⟨.polynomial 97, [9, 62, 10], ⟨349, true, (496619/1000000)⟩⟩, ⟨.polynomial 53, [60, 5, 4], ⟨146, true, (12759/40000)⟩⟩, ⟨.polynomial 57, [10, 58, 57], ⟨689, true, (147791/500000)⟩⟩, ⟨.polynomial 62, [17], ⟨134, false, (867873/1000000)⟩⟩, ⟨.polynomial 62, [24], ⟨145, false, (291249/1000000)⟩⟩]
def state69 : List Endpoint := [⟨145, false, (291249/1000000)⟩, ⟨134, false, (867873/1000000)⟩, ⟨689, true, (147791/500000)⟩, ⟨146, true, (12759/40000)⟩, ⟨349, true, (496619/1000000)⟩, ⟨247, true, (147561/500000)⟩, ⟨146, false, (523741/1000000)⟩, ⟨279, true, (55001/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨145, false, (291249/1000000)⟩, ⟨134, false, (867873/1000000)⟩, ⟨689, true, (147791/500000)⟩, ⟨146, true, (12759/40000)⟩, ⟨349, true, (496619/1000000)⟩, ⟨247, true, (147561/500000)⟩, ⟨146, false, (523741/1000000)⟩, ⟨279, true, (55001/250000)⟩, ⟨167, true, (116853/1000000)⟩, ⟨467, true, (54561/500000)⟩, ⟨67, true, (22421/200000)⟩, ⟨346, true, (218467/1000000)⟩, ⟨678, true, (54791/500000)⟩, ⟨347, true, (136259/500000)⟩, ⟨479, true, (131101/1000000)⟩, ⟨269, true, (224849/1000000)⟩, ⟨268, true, (143937/1000000)⟩, ⟨569, true, (63827/200000)⟩, ⟨389, true, (373191/1000000)⟩, ⟨245, true, (186759/500000)⟩, ⟨48, true, (341173/1000000)⟩, ⟨468, true, (155173/1000000)⟩, ⟨56, false, (468827/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨378, false, (151218730717/500000000000)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 23, 24, 28, 33, 51, 52, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [22, 30, 10, 47, 20, 34, 21], ⟨478, true, (77281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [27, 15, 8, 6, 47, 40, 19], ⟨378, true, (93671/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [27, 4, 17, 18, 21, 36, 35], ⟨456, true, (187599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [4, 6, 41, 14, 26, 3], ⟨456, false, (269497/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 12, 13, 36, 37, 35, 21], ⟨579, true, (66577/500000)⟩⟩, ⟨.polynomial 64, [35, 17], ⟨58, true, (88679/125000)⟩⟩, ⟨.polynomial 0, [16, 35], ⟨89, true, (142391/200000)⟩⟩, ⟨.polynomial 66, [44, 16], ⟨134, true, (177243/250000)⟩⟩]
def state70 : List Endpoint := [⟨134, true, (177243/250000)⟩, ⟨89, true, (142391/200000)⟩, ⟨58, true, (88679/125000)⟩, ⟨579, true, (66577/500000)⟩, ⟨456, false, (269497/1000000)⟩, ⟨456, true, (187599/1000000)⟩, ⟨378, true, (93671/500000)⟩, ⟨478, true, (77281/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 69, [53, 51, 5], ⟨245, true, (373599/1000000)⟩⟩, ⟨.polynomial 73, [7, 44, 37], ⟨389, true, (186671/500000)⟩⟩, ⟨.polynomial 24, [23, 38, 45, 9, 34], ⟨479, true, (131327/1000000)⟩⟩, ⟨.polynomial 91, [56, 46, 52, 15, 16, 47, 38], ⟨467, true, (13659/125000)⟩⟩, ⟨.polynomial 85, [3, 41, 55, 1, 57, 7, 8], ⟨279, true, (220193/1000000)⟩⟩, ⟨.polynomial 47, [58, 54, 1], ⟨247, true, (36909/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [40, 3, 1, 0, 60, 53, 4], ⟨378, true, (187441/1000000)⟩⟩]
def state71 : List Endpoint := [⟨378, true, (187441/1000000)⟩, ⟨247, true, (36909/125000)⟩, ⟨279, true, (220193/1000000)⟩, ⟨467, true, (13659/125000)⟩, ⟨479, true, (131327/1000000)⟩, ⟨389, true, (186671/500000)⟩, ⟨245, true, (373599/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-88679/125000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-142391/200000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-186671/500000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-177243/250000),[])]
def factor6 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-187441/1000000),[])]
def factor7 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-36909/125000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]),(-1,[3])]
def factor12 : Polynomial := [(1,[2]),(-1,[4])]
def factor13 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (2,4,5,7) [6] false
end CoordinateRelation14
def factor14 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 9]), (-1,[1, 9]), (-1,[8])]
namespace CoordinateRelation15
def rel : Relation := Relation.quad (3,8,9,6) [7] false
end CoordinateRelation15
def factor15 : Polynomial := [(-1,[6, 13]), (1,[7, 12]), (-1,[2, 7]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (88679/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((88679/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (142391/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((142391/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (186671/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((186671/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (177243/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((177243/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (187441/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((187441/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (36909/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((36909/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation15.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation15.rel.index facts true).getD [] = (CoordinateRelation15.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation15.rel.terms) hs (by decide +kernel) hr
    unfold factor15
    norm_num [CoordinateRelation15.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(50567/125000)), ((31/251),(103501/250000)), ((672937/1000000),(220/251)), ((627529/1000000),(220/251)), ((672937/1000000),(220/251)), ((627529/1000000),(220/251)), ((181903/500000),(333963/500000)), ((43301/200000),(12243/25000)), ((1023537/2000000),(631261/1000000)), ((304287/500000),(736731/1000000)), ((211493/250000),1), ((31/251),(371787/1000000)), ((31/251),(414393/1000000)), ((105781/125000),1)]

def box0 : Box := [((31/251),(405793/1000000)), ((31/251),(103549/250000)), ((83969/125000),(220/251)), ((627113/1000000),(220/251)), ((83969/125000),(220/251)), ((623517/1000000),(220/251)), ((363143/1000000),(669927/1000000)), ((43301/200000),(491859/1000000)), ((1023537/2000000),(159109/250000)), ((302713/500000),(73887/100000)), ((844847/1000000),1), ((31/251),(186101/500000)), ((31/251),(416191/1000000)), ((210067/250000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(186101/500000)⟩, ⟨1,0,false,(405793/1000000)⟩, ⟨2,1,false,(103549/250000)⟩, ⟨3,12,false,(416191/1000000)⟩, ⟨4,10,true,(168207/200000)⟩, ⟨5,3,true,(627113/1000000)⟩, ⟨6,10,true,(844847/1000000)⟩, ⟨7,6,true,(363143/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(405793/1000000)), ((31/251),(103549/250000)), ((672451/1000000),(220/251)), ((627113/1000000),(220/251)), ((672451/1000000),(220/251)), ((627113/1000000),(220/251)), ((363143/1000000),(669927/1000000)), ((43301/200000),(15341/31250)), ((1023537/2000000),(634981/1000000)), ((304249/500000),(737923/1000000)), ((844847/1000000),1), ((31/251),(186101/500000)), ((31/251),(416191/1000000)), ((168313/200000),1)]
def cutGroup1 : List Cut := [⟨8,8,false,(634981/1000000)⟩, ⟨8,9,false,(737923/1000000)⟩, ⟨8,13,true,(168313/200000)⟩, ⟨9,9,true,(304249/500000)⟩, ⟨10,4,true,(672451/1000000)⟩, ⟨11,5,true,(627113/1000000)⟩, ⟨12,2,true,(672451/1000000)⟩, ⟨13,7,false,(15341/31250)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(12667/31250)), ((31/251),(103519/250000)), ((672451/1000000),(220/251)), ((156843/250000),(220/251)), ((672451/1000000),(220/251)), ((627113/1000000),(220/251)), ((363143/1000000),(334119/500000)), ((43301/200000),(15341/31250)), ((1023537/2000000),(634439/1000000)), ((304249/500000),(737923/1000000)), ((845471/1000000),1), ((31/251),(46493/125000)), ((31/251),(414513/1000000)), ((168313/200000),1)]
def cutGroup2 : List Cut := [⟨14,8,false,(634439/1000000)⟩, ⟨15,6,false,(334119/500000)⟩, ⟨0,11,false,(46493/125000)⟩, ⟨1,0,false,(12667/31250)⟩, ⟨2,1,false,(103519/250000)⟩, ⟨3,12,false,(414513/1000000)⟩, ⟨5,3,true,(156843/250000)⟩, ⟨6,10,true,(845471/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(12667/31250)), ((31/251),(103519/250000)), ((168219/250000),(220/251)), ((156843/250000),(220/251)), ((168219/250000),(220/251)), ((156843/250000),(220/251)), ((7269/20000),(334119/500000)), ((43301/200000),(15341/31250)), ((1023537/2000000),(157851/250000)), ((121709/200000),(11513/15625)), ((845471/1000000),1), ((31/251),(46493/125000)), ((31/251),(414513/1000000)), ((423051/500000),1)]
def cutGroup3 : List Cut := [⟨7,6,true,(7269/20000)⟩, ⟨8,8,false,(157851/250000)⟩, ⟨8,9,false,(11513/15625)⟩, ⟨8,13,true,(423051/500000)⟩, ⟨9,9,true,(121709/200000)⟩, ⟨10,4,true,(168219/250000)⟩, ⟨11,5,true,(156843/250000)⟩, ⟨12,2,true,(168219/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(50567/125000)), ((31/251),(103501/250000)), ((168219/250000),(220/251)), ((627529/1000000),(220/251)), ((168219/250000),(220/251)), ((156843/250000),(220/251)), ((7269/20000),(167011/250000)), ((43301/200000),(489821/1000000)), ((1023537/2000000),(157851/250000)), ((121709/200000),(11513/15625)), ((211493/250000),1), ((31/251),(371787/1000000)), ((31/251),(414393/1000000)), ((423051/500000),1)]
def cutGroup4 : List Cut := [⟨13,7,false,(489821/1000000)⟩, ⟨15,6,false,(167011/250000)⟩, ⟨0,11,false,(371787/1000000)⟩, ⟨1,0,false,(50567/125000)⟩, ⟨2,1,false,(103501/250000)⟩, ⟨3,12,false,(414393/1000000)⟩, ⟨5,3,true,(627529/1000000)⟩, ⟨6,10,true,(211493/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(50567/125000)), ((31/251),(103501/250000)), ((672937/1000000),(220/251)), ((627529/1000000),(220/251)), ((672937/1000000),(220/251)), ((627529/1000000),(220/251)), ((181903/500000),(167011/250000)), ((43301/200000),(489821/1000000)), ((1023537/2000000),(631261/1000000)), ((304287/500000),(736731/1000000)), ((211493/250000),1), ((31/251),(371787/1000000)), ((31/251),(414393/1000000)), ((105781/125000),1)]
def cutGroup5 : List Cut := [⟨7,6,true,(181903/500000)⟩, ⟨8,8,false,(631261/1000000)⟩, ⟨8,9,false,(736731/1000000)⟩, ⟨8,13,true,(105781/125000)⟩, ⟨9,9,true,(304287/500000)⟩, ⟨10,4,true,(672937/1000000)⟩, ⟨11,5,true,(627529/1000000)⟩, ⟨12,2,true,(672937/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨13,7,false,(12243/25000)⟩, ⟨15,6,false,(333963/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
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
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((276655710749/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-172166750761/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3488315067741/31375000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-75748136617/400000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-88395005037/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-278361193/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-572727897051/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-626604258433/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((5771843005701/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-182111165373/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((10479608350541/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-153332808269/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((3781233439409/251000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-91444275143/1000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-71736156403/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((4832687405369/502000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((133459240849077/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨179, false, (121490617623/500000000000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨457, false, (376103108403/2000000000000)⟩, ⟨389, false, (133364912333169/251000000000000)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨139, false, (147214569849147/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨357, false, (183092213/502000000)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12905341281/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (133459240849077/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (134866888849077/251000000000000)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨24, false, (4705689248183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (10151293867/62500000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (47641820331677/502000000000000)⟩, ⟨489, true, (74882152697/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (112597468383/500000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (162487966557/1000000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (188815951019531/1968781250000000)⟩, ⟨37, true, (172166750761/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (3102553997/25200400000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (121490617623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((121490617623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,8) true (1449114321/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 true
              [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10])] ((1449114321/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (376103108403/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((376103108403/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (133364912333169/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((133364912333169/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (24070224333/80000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((24070224333/80000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (147214569849147/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((147214569849147/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (183092213/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((183092213/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (25872647341/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((25872647341/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12905341281/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12905341281/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (201851351331677/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((201851351331677/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (133459240849077/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((133459240849077/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (134866888849077/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((134866888849077/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51624391933/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51624391933/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (4714861373183/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4714861373183/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (4705689248183/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((4705689248183/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (10151293867/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-10151293867/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,7) true (47641820331677/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-47641820331677/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,8,9) false (74882152697/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-74882152697/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (112597468383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-112597468383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (626604258433/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-626604258433/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (162487966557/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-162487966557/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (188815951019531/1968781250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-188815951019531/1968781250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (172166750761/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-172166750761/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (3102553997/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-3102553997/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 9 0 5 6 8
def clause : Clause := [[(-1,[56, 389]), (1,[568, 39]), (-1,[68, 359]), (-1,[58, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 9 2 1 6 7
def clause : Clause := [[(-1,[126, 379]), (1,[167, 239]), (-1,[267, 139]), (-1,[127, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.six 3 6 2 4 5 7
def clause : Clause := [[(-1,[245, 367]), (-1,[457, 236]), (-1,[257, 346]), (1,[247, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.1
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 29], ⟨67, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [89, 80, 63], ⟨25, true, (61823/200000)⟩⟩, ⟨.polynomial 2, [22, 77, 30], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [19, 68, 42], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [19, 70, 63], ⟨467, false, (43219/200000)⟩⟩, ⟨.polynomial 5, [67, 65, 40], ⟨125, true, (250603/500000)⟩⟩, ⟨.polynomial 6, [60, 50, 43], ⟨349, true, (205597/500000)⟩⟩, ⟨.polynomial 7, [98, 85, 5, 92, 31], ⟨28, true, (107459/1000000)⟩⟩]
def state0 : List Endpoint := [⟨28, true, (107459/1000000)⟩, ⟨349, true, (205597/500000)⟩, ⟨125, true, (250603/500000)⟩, ⟨467, false, (43219/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩, ⟨25, true, (61823/200000)⟩, ⟨67, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 83, 93, 88, 29], ⟨36, true, (26041/250000)⟩⟩, ⟨.polynomial 9, [89, 82, 86, 84, 30], ⟨69, true, (230777/1000000)⟩⟩, ⟨.polynomial 10, [100, 73, 8, 76, 27], ⟨26, true, (20573/200000)⟩⟩, ⟨.polynomial 11, [67, 59, 64, 63, 21], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [67, 57, 5, 62, 17], ⟨346, true, (43811/250000)⟩⟩, ⟨.polynomial 13, [65, 58, 64, 63, 18], ⟨356, true, (154283/1000000)⟩⟩, ⟨.polynomial 14, [86, 53, 79, 69, 30], ⟨347, true, (4763/20000)⟩⟩, ⟨.polynomial 15, [102, 77, 94, 86, 40], ⟨357, true, (150539/1000000)⟩⟩]
def state1 : List Endpoint := [⟨357, true, (150539/1000000)⟩, ⟨347, true, (4763/20000)⟩, ⟨356, true, (154283/1000000)⟩, ⟨346, true, (43811/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨26, true, (20573/200000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨36, true, (26041/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 50, 63, 58, 24], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 17, [83, 63, 76, 4, 12], ⟨236, true, (115443/1000000)⟩⟩, ⟨.polynomial 18, [100, 80, 97, 83, 20], ⟨27, true, (18397/100000)⟩⟩, ⟨.polynomial 19, [105, 52, 98, 65, 26], ⟨67, true, (55757/500000)⟩⟩, ⟨.polynomial 20, [106, 47, 94, 64, 24], ⟨79, true, (192669/1000000)⟩⟩, ⟨.polynomial 21, [100, 50, 0, 54, 20], ⟨579, true, (96033/1000000)⟩⟩, ⟨.polynomial 22, [92, 49, 80, 66, 26], ⟨279, true, (6899/40000)⟩⟩, ⟨.polynomial 23, [88, 53, 81, 62, 19], ⟨478, true, (102863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (102863/1000000)⟩, ⟨279, true, (6899/40000)⟩, ⟨579, true, (96033/1000000)⟩, ⟨79, true, (192669/1000000)⟩, ⟨67, true, (55757/500000)⟩, ⟨27, true, (18397/100000)⟩, ⟨236, true, (115443/1000000)⟩, ⟨149, true, (2259/20000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 51, 68, 0, 28], ⟨479, true, (21081/200000)⟩⟩, ⟨.polynomial 25, [74, 52, 69, 55, 25], ⟨378, true, (142381/1000000)⟩⟩, ⟨.polynomial 26, [18, 69, 99, 95, 37], ⟨38, true, (53921/500000)⟩⟩, ⟨.polynomial 27, [19, 55, 102, 84, 47], ⟨268, true, (53921/500000)⟩⟩, ⟨.polynomial 28, [106, 56, 103, 60, 48], ⟨568, true, (238143/1000000)⟩⟩, ⟨.polynomial 29, [98, 65, 86, 82, 32], ⟨248, true, (36921/250000)⟩⟩, ⟨.polynomial 30, [105, 91, 58, 28, 103, 93, 27], ⟨258, true, (175157/500000)⟩⟩, ⟨.polynomial 31, [81, 93, 77, 25, 80, 94, 50], ⟨167, true, (107847/1000000)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (107847/1000000)⟩, ⟨258, true, (175157/500000)⟩, ⟨248, true, (36921/250000)⟩, ⟨568, true, (238143/1000000)⟩, ⟨268, true, (53921/500000)⟩, ⟨38, true, (53921/500000)⟩, ⟨378, true, (142381/1000000)⟩, ⟨479, true, (21081/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 93, 77, 26, 79, 95, 51], ⟨169, true, (6541/50000)⟩⟩, ⟨.polynomial 33, [72, 2, 63, 101, 71, 95, 46], ⟨478, true, (51547/500000)⟩⟩, ⟨.polynomial 34, [89, 93, 73, 16, 83, 100, 43], ⟨126, true, (246487/1000000)⟩⟩, ⟨.polynomial 35, [102, 81, 74, 17, 100, 85, 31], ⟨346, true, (100323/500000)⟩⟩, ⟨.polynomial 36, [119, 79, 111, 29, 117, 81, 59], ⟨468, true, (54999/500000)⟩⟩, ⟨.polynomial 37, [112, 77, 65, 121, 27, 78, 57], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 38, [113, 16, 66, 117, 111, 71, 39], ⟨69, true, (135073/500000)⟩⟩, ⟨.polynomial 38, [114, 17, 67, 118, 112, 72, 36], ⟨578, true, (49267/250000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (49267/250000)⟩, ⟨69, true, (135073/500000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (54999/500000)⟩, ⟨346, true, (100323/500000)⟩, ⟨126, true, (246487/1000000)⟩, ⟨478, true, (51547/500000)⟩, ⟨169, true, (6541/50000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (49267/250000)⟩, ⟨69, true, (135073/500000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (54999/500000)⟩, ⟨346, true, (100323/500000)⟩, ⟨126, true, (246487/1000000)⟩, ⟨478, true, (51547/500000)⟩, ⟨169, true, (6541/50000)⟩, ⟨167, true, (107847/1000000)⟩, ⟨248, true, (36921/250000)⟩, ⟨568, true, (238143/1000000)⟩, ⟨268, true, (53921/500000)⟩, ⟨38, true, (53921/500000)⟩, ⟨378, true, (142381/1000000)⟩, ⟨479, true, (21081/200000)⟩, ⟨279, true, (6899/40000)⟩, ⟨579, true, (96033/1000000)⟩, ⟨67, true, (55757/500000)⟩, ⟨27, true, (18397/100000)⟩, ⟨236, true, (115443/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨357, true, (150539/1000000)⟩, ⟨356, true, (154283/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨26, true, (20573/200000)⟩, ⟨36, true, (26041/250000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨457, false, (376103108403/2000000000000)⟩, ⟨389, false, (133364912333169/251000000000000)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨139, false, (147214569849147/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12905341281/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (134866888849077/251000000000000)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨24, false, (4705689248183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 28, 29, 31, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 74, 79, 80, 81, 82, 84, 85, 86, 90, 92, 93, 95, 96, 99, 100, 102, 103, 104, 106, 109, 115, 116, 118, 119, 123, 124, 127, 129, 131] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [23, 17, 76, 61, 12, 53, 46], ⟨678, true, (99449/1000000)⟩⟩, ⟨.polynomial 40, [67, 9, 59, 62, 66, 54, 33], ⟨467, true, (101937/1000000)⟩⟩, ⟨.polynomial 41, [20, 79, 71], ⟨25, true, (36997/100000)⟩⟩, ⟨.polynomial 42, [81, 77, 6], ⟨48, true, (147999/500000)⟩⟩, ⟨.polynomial 43, [81, 21, 57], ⟨56, true, (148757/500000)⟩⟩, ⟨.polynomial 44, [82, 48, 5], ⟨78, false, (586427/1000000)⟩⟩, ⟨.polynomial 45, [25, 76, 28], ⟨235, true, (181363/500000)⟩⟩, ⟨.polynomial 46, [26, 74, 68], ⟨237, true, (301443/1000000)⟩⟩]
def state5 : List Endpoint := [⟨237, true, (301443/1000000)⟩, ⟨235, true, (181363/500000)⟩, ⟨78, false, (586427/1000000)⟩, ⟨56, true, (148757/500000)⟩, ⟨48, true, (147999/500000)⟩, ⟨25, true, (36997/100000)⟩, ⟨467, true, (101937/1000000)⟩, ⟨678, true, (99449/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [80, 78, 10], ⟨245, true, (309163/1000000)⟩⟩, ⟨.polynomial 48, [48, 78, 36], ⟨245, false, (248573/500000)⟩⟩, ⟨.polynomial 49, [82, 77, 8], ⟨247, true, (287937/1000000)⟩⟩, ⟨.polynomial 50, [81, 22, 21], ⟨258, true, (87797/200000)⟩⟩, ⟨.polynomial 51, [33, 71, 28], ⟨359, true, (84893/250000)⟩⟩, ⟨.polynomial 52, [75, 74, 21], ⟨137, true, (293847/1000000)⟩⟩, ⟨.polynomial 53, [76, 74, 21], ⟨139, true, (15841/50000)⟩⟩, ⟨.polynomial 54, [28, 74, 64], ⟨389, true, (328381/1000000)⟩⟩]
def state6 : List Endpoint := [⟨389, true, (328381/1000000)⟩, ⟨139, true, (15841/50000)⟩, ⟨137, true, (293847/1000000)⟩, ⟨359, true, (84893/250000)⟩, ⟨258, true, (87797/200000)⟩, ⟨247, true, (287937/1000000)⟩, ⟨245, false, (248573/500000)⟩, ⟨245, true, (309163/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [71, 14, 24], ⟨146, true, (4731/15625)⟩⟩, ⟨.polynomial 56, [72, 23, 68], ⟨148, true, (144547/500000)⟩⟩, ⟨.polynomial 57, [16, 32, 68], ⟨469, true, (150171/500000)⟩⟩, ⟨.polynomial 58, [72, 35, 69], ⟨569, true, (282033/1000000)⟩⟩, ⟨.polynomial 59, [19, 70, 69], ⟨689, true, (285449/1000000)⟩⟩, ⟨.polynomial 60, [14, 11], ⟨234, true, (46613/250000)⟩⟩, ⟨.polynomial 61, [9, 50], ⟨589, true, (81601/500000)⟩⟩, ⟨.polynomial 62, [1], ⟨123, true, (46613/250000)⟩⟩]
def state7 : List Endpoint := [⟨123, true, (46613/250000)⟩, ⟨589, true, (81601/500000)⟩, ⟨234, true, (46613/250000)⟩, ⟨689, true, (285449/1000000)⟩, ⟨569, true, (282033/1000000)⟩, ⟨469, true, (150171/500000)⟩, ⟨148, true, (144547/500000)⟩, ⟨146, true, (4731/15625)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [89], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 64, [88], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [74, 98, 104, 50, 73, 70], ⟨56, false, (496981/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [74, 96, 104, 45, 109, 73], ⟨37, false, (590889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 97, 105, 46, 108, 21], ⟨357, true, (163493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [76, 98, 106, 47, 25, 38, 86], ⟨478, true, (132867/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 52, 25, 55, 105, 15, 84], ⟨169, true, (42243/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 92, 48, 56, 27, 95, 1], ⟨468, true, (131977/1000000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (131977/1000000)⟩, ⟨169, true, (42243/250000)⟩, ⟨478, true, (132867/1000000)⟩, ⟨357, true, (163493/1000000)⟩, ⟨37, false, (590889/1000000)⟩, ⟨56, false, (496981/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 85, 49, 109, 28, 89, 0], ⟨478, true, (3457/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [27, 32, 107, 50, 115, 25, 106], ⟨236, true, (15757/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [76, 13, 35, 108, 113, 91, 90], ⟨456, true, (76787/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [77, 14, 36, 109, 111, 12], ⟨568, true, (60833/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [26, 1, 106, 108, 83, 80], ⟨56, false, (476721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,8, false⟩, [27, 2, 107, 109, 46, 25], ⟨268, true, (54873/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [28, 3, 108, 110, 78, 96], ⟨146, false, (525463/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [79, 94, 107, 28, 79], ⟨127, false, (247779/500000)⟩⟩]
def state9 : List Endpoint := [⟨127, false, (247779/500000)⟩, ⟨146, false, (525463/1000000)⟩, ⟨268, true, (54873/500000)⟩, ⟨56, false, (476721/1000000)⟩, ⟨568, true, (60833/250000)⟩, ⟨456, true, (76787/500000)⟩, ⟨236, true, (15757/125000)⟩, ⟨478, true, (3457/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, false, (247779/500000)⟩, ⟨146, false, (525463/1000000)⟩, ⟨268, true, (54873/500000)⟩, ⟨56, false, (476721/1000000)⟩, ⟨568, true, (60833/250000)⟩, ⟨236, true, (15757/125000)⟩, ⟨478, true, (3457/25000)⟩, ⟨169, true, (42243/250000)⟩, ⟨357, true, (163493/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (46613/250000)⟩, ⟨234, true, (46613/250000)⟩, ⟨689, true, (285449/1000000)⟩, ⟨569, true, (282033/1000000)⟩, ⟨469, true, (150171/500000)⟩, ⟨148, true, (144547/500000)⟩, ⟨146, true, (4731/15625)⟩, ⟨389, true, (328381/1000000)⟩, ⟨137, true, (293847/1000000)⟩, ⟨247, true, (287937/1000000)⟩, ⟨245, false, (248573/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨56, true, (148757/500000)⟩, ⟨25, true, (36997/100000)⟩, ⟨467, true, (101937/1000000)⟩, ⟨678, true, (99449/1000000)⟩, ⟨69, true, (135073/500000)⟩, ⟨346, true, (100323/500000)⟩, ⟨126, true, (246487/1000000)⟩, ⟨167, true, (107847/1000000)⟩, ⟨38, true, (53921/500000)⟩, ⟨279, true, (6899/40000)⟩, ⟨67, true, (55757/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨389, false, (133364912333169/251000000000000)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨139, false, (147214569849147/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12905341281/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 9, 11, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 31, 35, 37, 38, 39, 41, 44, 45, 48, 52, 55, 57, 60, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 121, 122] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [48, 61, 74, 20, 12, 71], ⟨347, true, (247769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [49, 62, 75, 21, 12, 43], ⟨137, false, (237887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [50, 63, 76, 22, 79, 36], ⟨479, true, (110741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [50, 28, 76, 81, 80, 35], ⟨269, true, (100203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [51, 29, 77, 82, 4, 65], ⟨167, false, (122407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [51, 20, 1, 83, 84, 75, 23], ⟨368, true, (58987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [52, 3, 38, 26, 85, 76, 24], ⟨378, true, (42581/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 20, 3, 9, 29, 70, 69], ⟨456, true, (81699/500000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (81699/500000)⟩, ⟨378, true, (42581/250000)⟩, ⟨368, true, (58987/500000)⟩, ⟨167, false, (122407/500000)⟩, ⟨269, true, (100203/500000)⟩, ⟨479, true, (110741/1000000)⟩, ⟨137, false, (237887/500000)⟩, ⟨347, true, (247769/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [50, 25, 76, 36, 17, 18], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [51, 70, 28, 8, 78, 73], ⟨157, true, (57521/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [50, 0, 29, 18, 95, 34, 94], ⟨27, true, (92927/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 41, 78, 79, 81, 27, 17], ⟨468, true, (140181/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,8, true⟩, [48, 67, 77, 5, 43, 62], ⟨78, false, (550791/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [14, 43, 38, 74, 75, 73, 27], ⟨579, true, (15807/125000)⟩⟩, ⟨.polynomial 65, [73, 40], ⟨58, true, (699299/1000000)⟩⟩, ⟨.polynomial 0, [48, 71], ⟨89, true, (177841/250000)⟩⟩]
def state11 : List Endpoint := [⟨89, true, (177841/250000)⟩, ⟨58, true, (699299/1000000)⟩, ⟨579, true, (15807/125000)⟩, ⟨78, false, (550791/1000000)⟩, ⟨468, true, (140181/1000000)⟩, ⟨27, true, (92927/500000)⟩, ⟨157, true, (57521/500000)⟩, ⟨456, false, (273533/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [89, 46], ⟨124, true, (707697/1000000)⟩⟩, ⟨.polynomial 67, [84, 42], ⟨134, true, (701787/1000000)⟩⟩, ⟨.polynomial 1, [7, 100, 93], ⟨25, true, (185927/500000)⟩⟩, ⟨.polynomial 68, [102, 99, 7], ⟨48, true, (326181/1000000)⟩⟩, ⟨.polynomial 69, [25, 16, 86], ⟨239, true, (209731/500000)⟩⟩, ⟨.polynomial 70, [99, 97, 13], ⟨245, true, (174699/500000)⟩⟩, ⟨.polynomial 71, [30, 87, 8], ⟨359, true, (382949/1000000)⟩⟩, ⟨.polynomial 72, [91, 17, 81], ⟨138, true, (151987/500000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (151987/500000)⟩, ⟨359, true, (382949/1000000)⟩, ⟨245, true, (174699/500000)⟩, ⟨239, true, (209731/500000)⟩, ⟨48, true, (326181/1000000)⟩, ⟨25, true, (185927/500000)⟩, ⟨134, true, (701787/1000000)⟩, ⟨124, true, (707697/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [92, 90, 31], ⟨139, true, (88743/250000)⟩⟩, ⟨.polynomial 74, [18, 90, 80], ⟨389, true, (89081/250000)⟩⟩, ⟨.polynomial 75, [87, 32, 83], ⟨148, true, (8107/25000)⟩⟩, ⟨.polynomial 76, [52, 24, 83], ⟨469, true, (152839/500000)⟩⟩, ⟨.polynomial 77, [87, 14, 84], ⟨569, true, (39057/125000)⟩⟩, ⟨.polynomial 7, [114, 14, 10, 60, 82], ⟨28, true, (2399/20000)⟩⟩, ⟨.polynomial 11, [102, 6, 100, 99, 72], ⟨358, true, (116469/1000000)⟩⟩, ⟨.polynomial 13, [100, 97, 8, 99, 69], ⟨356, true, (34153/200000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (34153/200000)⟩, ⟨358, true, (116469/1000000)⟩, ⟨28, true, (2399/20000)⟩, ⟨569, true, (39057/125000)⟩, ⟨469, true, (152839/500000)⟩, ⟨148, true, (8107/25000)⟩, ⟨389, true, (89081/250000)⟩, ⟨139, true, (88743/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨356, true, (34153/200000)⟩, ⟨358, true, (116469/1000000)⟩, ⟨28, true, (2399/20000)⟩, ⟨569, true, (39057/125000)⟩, ⟨469, true, (152839/500000)⟩, ⟨148, true, (8107/25000)⟩, ⟨389, true, (89081/250000)⟩, ⟨139, true, (88743/250000)⟩, ⟨359, true, (382949/1000000)⟩, ⟨245, true, (174699/500000)⟩, ⟨239, true, (209731/500000)⟩, ⟨48, true, (326181/1000000)⟩, ⟨134, true, (701787/1000000)⟩, ⟨124, true, (707697/1000000)⟩, ⟨89, true, (177841/250000)⟩, ⟨58, true, (699299/1000000)⟩, ⟨579, true, (15807/125000)⟩, ⟨78, false, (550791/1000000)⟩, ⟨468, true, (140181/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨167, false, (122407/500000)⟩, ⟨127, false, (247779/500000)⟩, ⟨146, false, (525463/1000000)⟩, ⟨56, false, (476721/1000000)⟩, ⟨568, true, (60833/250000)⟩, ⟨478, true, (3457/25000)⟩, ⟨345, false, (153/500)⟩, ⟨234, true, (46613/250000)⟩, ⟨689, true, (285449/1000000)⟩, ⟨137, true, (293847/1000000)⟩, ⟨247, true, (287937/1000000)⟩, ⟨245, false, (248573/500000)⟩, ⟨56, true, (148757/500000)⟩, ⟨69, true, (135073/500000)⟩, ⟨126, true, (246487/1000000)⟩, ⟨67, true, (55757/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨139, false, (147214569849147/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12905341281/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 27, 32, 33, 35, 36, 38, 41, 44, 45, 51, 52, 53, 55, 59, 61, 65, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 117] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [27, 60, 30, 12, 48], ⟨347, true, (250327/1000000)⟩⟩, ⟨.polynomial 16, [13, 60, 8, 64, 41], ⟨149, true, (124481/1000000)⟩⟩, ⟨.polynomial 78, [82, 76, 34, 77, 21], ⟨26, true, (132773/1000000)⟩⟩, ⟨.polynomial 79, [37, 69, 74, 70, 23], ⟨236, true, (32241/250000)⟩⟩, ⟨.polynomial 80, [79, 28, 78, 22, 23], ⟨268, true, (16299/125000)⟩⟩, ⟨.polynomial 81, [80, 8, 79, 9, 24], ⟨269, true, (105081/500000)⟩⟩, ⟨.polynomial 24, [5, 61, 70, 31, 43], ⟨479, true, (30029/250000)⟩⟩, ⟨.polynomial 26, [9, 13, 21, 83, 50], ⟨38, true, (62121/500000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (62121/500000)⟩, ⟨479, true, (30029/250000)⟩, ⟨269, true, (105081/500000)⟩, ⟨268, true, (16299/125000)⟩, ⟨236, true, (32241/250000)⟩, ⟨26, true, (132773/1000000)⟩, ⟨149, true, (124481/1000000)⟩, ⟨347, true, (250327/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [84, 41, 14, 5, 18, 85, 51], ⟨36, true, (127147/1000000)⟩⟩, ⟨.polynomial 34, [21, 80, 69, 5, 38, 84, 50], ⟨126, true, (10187/40000)⟩⟩, ⟨.polynomial 35, [23, 76, 70, 6, 40, 77, 31], ⟨346, true, (4221/20000)⟩⟩, ⟨.polynomial 83, [43, 17, 88, 19, 26, 76, 63], ⟨568, true, (126101/500000)⟩⟩, ⟨.polynomial 84, [2, 76, 83, 19, 84, 77, 61], ⟨167, true, (113991/1000000)⟩⟩, ⟨.polynomial 85, [13, 73, 71, 25, 79, 76, 35], ⟨357, true, (176289/1000000)⟩⟩, ⟨.polynomial 38, [91, 30, 42, 93, 28, 72, 50], ⟨69, true, (283851/1000000)⟩⟩, ⟨.polynomial 39, [16, 50, 30, 81, 7, 73, 68], ⟨678, true, (102199/1000000)⟩⟩]
def state15 : List Endpoint := [⟨678, true, (102199/1000000)⟩, ⟨69, true, (283851/1000000)⟩, ⟨357, true, (176289/1000000)⟩, ⟨167, true, (113991/1000000)⟩, ⟨568, true, (126101/500000)⟩, ⟨346, true, (4221/20000)⟩, ⟨126, true, (10187/40000)⟩, ⟨36, true, (127147/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 40, [86, 3, 79, 82, 28, 74, 56], ⟨467, true, (103629/1000000)⟩⟩, ⟨.polynomial 86, [26, 73, 91, 10, 92, 33, 36], ⟨279, true, (202627/1000000)⟩⟩, ⟨.polynomial 45, [14, 92, 18], ⟨235, true, (392729/1000000)⟩⟩, ⟨.polynomial 46, [15, 90, 85], ⟨237, true, (78741/250000)⟩⟩, ⟨.polynomial 49, [95, 91, 3], ⟨247, true, (289629/1000000)⟩⟩, ⟨.polynomial 50, [95, 16, 9], ⟨258, true, (237797/500000)⟩⟩, ⟨.polynomial 51, [8, 86, 38], ⟨359, true, (79149/200000)⟩⟩, ⟨.polynomial 52, [90, 89, 10], ⟨137, true, (299991/1000000)⟩⟩]
def state16 : List Endpoint := [⟨137, true, (299991/1000000)⟩, ⟨359, true, (79149/200000)⟩, ⟨258, true, (237797/500000)⟩, ⟨247, true, (289629/1000000)⟩, ⟨237, true, (78741/250000)⟩, ⟨235, true, (392729/1000000)⟩, ⟨279, true, (202627/1000000)⟩, ⟨467, true, (103629/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [84, 7, 11], ⟨146, true, (15531/50000)⟩⟩, ⟨.polynomial 57, [8, 18, 81], ⟨469, true, (63349/200000)⟩⟩, ⟨.polynomial 59, [10, 82, 81], ⟨689, true, (288199/1000000)⟩⟩, ⟨.polynomial 60, [8, 58], ⟨234, true, (100937/500000)⟩⟩, ⟨.polynomial 62, [0], ⟨123, true, (100937/500000)⟩⟩, ⟨.polynomial 63, [41], ⟨145, false, (298213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [83, 30, 62, 21, 108, 37, 89], ⟨169, true, (90961/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 89, 66, 110, 42, 93, 49], ⟨478, true, (147693/1000000)⟩⟩]
def state17 : List Endpoint := [⟨478, true, (147693/1000000)⟩, ⟨169, true, (90961/500000)⟩, ⟨145, false, (298213/1000000)⟩, ⟨123, true, (100937/500000)⟩, ⟨234, true, (100937/500000)⟩, ⟨689, true, (288199/1000000)⟩, ⟨469, true, (63349/200000)⟩, ⟨146, true, (15531/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [49, 16, 109, 67, 113, 12, 108], ⟨236, true, (65239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [81, 93, 105, 12, 81], ⟨127, false, (246933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [82, 94, 106, 13, 6, 46], ⟨347, true, (126659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [83, 95, 107, 14, 6, 77], ⟨137, false, (236223/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [83, 19, 107, 111, 2, 96], ⟨167, false, (48781/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [83, 30, 19, 16, 113, 106, 43], ⟨378, true, (45003/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 11, 32, 33, 47, 100, 99], ⟨456, true, (35461/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [81, 14, 106, 28, 65, 9], ⟨456, false, (271657/1000000)⟩⟩]
def state18 : List Endpoint := [⟨456, false, (271657/1000000)⟩, ⟨456, true, (35461/200000)⟩, ⟨378, true, (45003/250000)⟩, ⟨167, false, (48781/200000)⟩, ⟨137, false, (236223/500000)⟩, ⟨347, true, (126659/500000)⟩, ⟨127, false, (246933/500000)⟩, ⟨236, true, (65239/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨456, false, (271657/1000000)⟩, ⟨456, true, (35461/200000)⟩, ⟨378, true, (45003/250000)⟩, ⟨167, false, (48781/200000)⟩, ⟨137, false, (236223/500000)⟩, ⟨347, true, (126659/500000)⟩, ⟨127, false, (246933/500000)⟩, ⟨236, true, (65239/500000)⟩, ⟨478, true, (147693/1000000)⟩, ⟨169, true, (90961/500000)⟩, ⟨145, false, (298213/1000000)⟩, ⟨234, true, (100937/500000)⟩, ⟨689, true, (288199/1000000)⟩, ⟨469, true, (63349/200000)⟩, ⟨137, true, (299991/1000000)⟩, ⟨359, true, (79149/200000)⟩, ⟨258, true, (237797/500000)⟩, ⟨247, true, (289629/1000000)⟩, ⟨467, true, (103629/1000000)⟩, ⟨678, true, (102199/1000000)⟩, ⟨69, true, (283851/1000000)⟩, ⟨357, true, (176289/1000000)⟩, ⟨167, true, (113991/1000000)⟩, ⟨568, true, (126101/500000)⟩, ⟨126, true, (10187/40000)⟩, ⟨479, true, (30029/250000)⟩, ⟨269, true, (105081/500000)⟩, ⟨149, true, (124481/1000000)⟩, ⟨569, true, (39057/125000)⟩, ⟨148, true, (8107/25000)⟩, ⟨89, true, (177841/250000)⟩, ⟨146, false, (525463/1000000)⟩, ⟨56, false, (476721/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨56, true, (148757/500000)⟩, ⟨67, true, (55757/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨139, false, (147214569849147/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (12905341281/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 23, 24, 25, 26, 27, 28, 30, 33, 34, 38, 43, 45, 54, 62, 63, 66, 71, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 22, 65, 66, 68, 29, 8], ⟨468, true, (149293/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 10, 65, 67, 68, 16], ⟨356, true, (86397/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [33, 24, 20, 62, 63, 61, 30], ⟨579, true, (412/3125)⟩⟩, ⟨.polynomial 65, [61, 22], ⟨58, true, (702049/1000000)⟩⟩, ⟨.polynomial 66, [73, 26], ⟨124, true, (713841/1000000)⟩⟩, ⟨.polynomial 67, [70, 23], ⟨134, true, (703479/1000000)⟩⟩, ⟨.polynomial 68, [84, 81, 5], ⟨48, true, (335293/1000000)⟩⟩, ⟨.polynomial 87, [14, 79, 5], ⟨235, true, (24767/62500)⟩⟩]
def state19 : List Endpoint := [⟨235, true, (24767/62500)⟩, ⟨48, true, (335293/1000000)⟩, ⟨134, true, (703479/1000000)⟩, ⟨124, true, (713841/1000000)⟩, ⟨58, true, (702049/1000000)⟩, ⟨579, true, (412/3125)⟩, ⟨356, true, (86397/500000)⟩, ⟨468, true, (149293/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 69, [15, 34, 72], ⟨239, true, (10841/25000)⟩⟩, ⟨.polynomial 70, [82, 81, 10], ⟨245, true, (72661/200000)⟩⟩, ⟨.polynomial 6, [15, 73, 35], ⟨349, true, (233217/500000)⟩⟩, ⟨.polynomial 71, [32, 74, 8], ⟨359, true, (401129/1000000)⟩⟩, ⟨.polynomial 73, [78, 76, 21], ⟨139, true, (183961/500000)⟩⟩, ⟨.polynomial 74, [15, 76, 68], ⟨389, true, (91503/250000)⟩⟩, ⟨.polynomial 75, [74, 22, 71], ⟨148, true, (333693/1000000)⟩⟩, ⟨.polynomial 77, [73, 12, 71], ⟨569, true, (3973/12500)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (3973/12500)⟩, ⟨148, true, (333693/1000000)⟩, ⟨389, true, (91503/250000)⟩, ⟨139, true, (183961/500000)⟩, ⟨359, true, (401129/1000000)⟩, ⟨349, true, (233217/500000)⟩, ⟨245, true, (72661/200000)⟩, ⟨239, true, (10841/25000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [83, 80, 4, 82, 55], ⟨356, true, (10853/62500)⟩⟩, ⟨.polynomial 14, [28, 77, 34, 11, 65], ⟨347, true, (253877/1000000)⟩⟩, ⟨.polynomial 88, [8, 45, 13, 79, 64], ⟨145, true, (63669/500000)⟩⟩, ⟨.polynomial 16, [13, 78, 6, 0, 60], ⟨149, true, (64047/500000)⟩⟩, ⟨.polynomial 78, [98, 92, 55, 93, 20], ⟨26, true, (133689/1000000)⟩⟩, ⟨.polynomial 79, [45, 86, 90, 87, 24], ⟨236, true, (132567/1000000)⟩⟩, ⟨.polynomial 80, [95, 45, 94, 21, 22], ⟨268, true, (137449/1000000)⟩⟩, ⟨.polynomial 81, [96, 7, 95, 36, 23], ⟨269, true, (108623/500000)⟩⟩]
def state21 : List Endpoint := [⟨269, true, (108623/500000)⟩, ⟨268, true, (137449/1000000)⟩, ⟨236, true, (132567/1000000)⟩, ⟨26, true, (133689/1000000)⟩, ⟨149, true, (64047/500000)⟩, ⟨145, true, (63669/500000)⟩, ⟨347, true, (253877/1000000)⟩, ⟨356, true, (10853/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [6, 79, 87, 32, 62], ⟨479, true, (124123/1000000)⟩⟩, ⟨.polynomial 82, [99, 45, 11, 4, 16, 100, 68], ⟨36, true, (26391/200000)⟩⟩, ⟨.polynomial 89, [20, 97, 86, 18, 40, 16, 71], ⟨347, true, (257837/1000000)⟩⟩, ⟨.polynomial 90, [82, 99, 39, 98, 83, 43, 71], ⟨678, true, (5291/50000)⟩⟩, ⟨.polynomial 34, [22, 97, 88, 6, 42, 101, 70], ⟨126, true, (51453/200000)⟩⟩, ⟨.polynomial 35, [24, 94, 89, 7, 46, 95, 35], ⟨346, true, (213927/1000000)⟩⟩, ⟨.polynomial 83, [65, 16, 105, 18, 26, 94, 82], ⟨568, true, (51619/200000)⟩⟩, ⟨.polynomial 91, [104, 94, 100, 20, 48, 95, 80], ⟨467, true, (52433/500000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (52433/500000)⟩, ⟨568, true, (51619/200000)⟩, ⟨346, true, (213927/1000000)⟩, ⟨126, true, (51453/200000)⟩, ⟨678, true, (5291/50000)⟩, ⟨347, true, (257837/1000000)⟩, ⟨36, true, (26391/200000)⟩, ⟨479, true, (124123/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨467, true, (52433/500000)⟩, ⟨568, true, (51619/200000)⟩, ⟨346, true, (213927/1000000)⟩, ⟨126, true, (51453/200000)⟩, ⟨678, true, (5291/50000)⟩, ⟨347, true, (257837/1000000)⟩, ⟨36, true, (26391/200000)⟩, ⟨479, true, (124123/1000000)⟩, ⟨269, true, (108623/500000)⟩, ⟨268, true, (137449/1000000)⟩, ⟨236, true, (132567/1000000)⟩, ⟨149, true, (64047/500000)⟩, ⟨145, true, (63669/500000)⟩, ⟨356, true, (10853/62500)⟩, ⟨569, true, (3973/12500)⟩, ⟨148, true, (333693/1000000)⟩, ⟨389, true, (91503/250000)⟩, ⟨139, true, (183961/500000)⟩, ⟨245, true, (72661/200000)⟩, ⟨48, true, (335293/1000000)⟩, ⟨134, true, (703479/1000000)⟩, ⟨579, true, (412/3125)⟩, ⟨468, true, (149293/1000000)⟩, ⟨456, false, (271657/1000000)⟩, ⟨456, true, (35461/200000)⟩, ⟨145, false, (298213/1000000)⟩, ⟨689, true, (288199/1000000)⟩, ⟨89, true, (177841/250000)⟩, ⟨146, false, (525463/1000000)⟩, ⟨56, false, (476721/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨56, true, (148757/500000)⟩, ⟨67, true, (55757/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨139, false, (147214569849147/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 22, 25, 26, 29, 31, 32, 33, 42, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 84, [3, 59, 65, 17, 66, 60, 45], ⟨167, true, (11591/100000)⟩⟩, ⟨.polynomial 85, [14, 57, 55, 21, 62, 13, 29], ⟨357, true, (177777/1000000)⟩⟩, ⟨.polynomial 38, [73, 23, 28, 75, 29, 56, 36], ⟨69, true, (285907/1000000)⟩⟩, ⟨.polynomial 86, [21, 55, 71, 10, 72, 24, 26], ⟨279, true, (106001/500000)⟩⟩, ⟨.polynomial 45, [14, 72, 17], ⟨235, true, (79843/200000)⟩⟩, ⟨.polynomial 92, [15, 13, 65], ⟨239, true, (442813/1000000)⟩⟩, ⟨.polynomial 93, [24, 50, 31], ⟨125, false, (811403/1000000)⟩⟩, ⟨.polynomial 49, [76, 72, 7], ⟨247, true, (145433/500000)⟩⟩]
def state23 : List Endpoint := [⟨247, true, (145433/500000)⟩, ⟨125, false, (811403/1000000)⟩, ⟨239, true, (442813/1000000)⟩, ⟨235, true, (79843/200000)⟩, ⟨279, true, (106001/500000)⟩, ⟨69, true, (285907/1000000)⟩, ⟨357, true, (177777/1000000)⟩, ⟨167, true, (11591/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 50, [76, 17, 9], ⟨258, true, (15267/31250)⟩⟩, ⟨.polynomial 94, [76, 5, 30], ⟨259, true, (218421/500000)⟩⟩, ⟨.polynomial 95, [75, 19, 14], ⟨278, true, (336269/1000000)⟩⟩, ⟨.polynomial 96, [16, 70, 18], ⟨349, true, (5937/12500)⟩⟩, ⟨.polynomial 51, [10, 71, 33], ⟨359, true, (402617/1000000)⟩⟩, ⟨.polynomial 52, [75, 74, 12], ⟨137, true, (30191/100000)⟩⟩, ⟨.polynomial 55, [70, 14, 13], ⟨146, true, (19611/62500)⟩⟩, ⟨.polynomial 57, [15, 22, 67], ⟨469, true, (321989/1000000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (321989/1000000)⟩, ⟨146, true, (19611/62500)⟩, ⟨137, true, (30191/100000)⟩, ⟨359, true, (402617/1000000)⟩, ⟨349, true, (5937/12500)⟩, ⟨278, true, (336269/1000000)⟩, ⟨259, true, (218421/500000)⟩, ⟨258, true, (15267/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [20, 68, 67], ⟨689, true, (14591/50000)⟩⟩, ⟨.polynomial 97, [7, 67], ⟨59, true, (563/3125)⟩⟩, ⟨.polynomial 60, [13, 49], ⟨234, true, (25651/125000)⟩⟩, ⟨.polynomial 62, [0], ⟨123, true, (25651/125000)⟩⟩, ⟨.polynomial 63, [32], ⟨134, false, (436331/500000)⟩⟩, ⟨.polynomial 63, [41], ⟨145, false, (296521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 35, 54, 28, 94, 39, 77], ⟨169, true, (93159/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 77, 56, 96, 42, 81, 45], ⟨478, true, (9453/62500)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (9453/62500)⟩, ⟨169, true, (93159/500000)⟩, ⟨145, false, (296521/1000000)⟩, ⟨134, false, (436331/500000)⟩, ⟨123, true, (25651/125000)⟩, ⟨234, true, (25651/125000)⟩, ⟨59, true, (563/3125)⟩, ⟨689, true, (14591/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [70, 7, 21, 95, 71, 6], ⟨56, false, (472559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [56, 49, 93, 94, 69, 37], ⟨146, false, (262373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 82, 92, 18, 70], ⟨127, false, (492629/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [71, 83, 93, 19, 7, 6], ⟨137, false, (468701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [71, 28, 93, 97, 1, 84], ⟨167, false, (6081/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [71, 36, 25, 21, 99, 93, 45], ⟨378, true, (183599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 13, 38, 39, 48, 88, 87], ⟨456, true, (36599/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 82, 27, 20, 49, 89, 88], ⟨457, true, (1521/12500)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (1521/12500)⟩, ⟨456, true, (36599/200000)⟩, ⟨378, true, (183599/1000000)⟩, ⟨167, false, (6081/25000)⟩, ⟨137, false, (468701/1000000)⟩, ⟨127, false, (492629/1000000)⟩, ⟨146, false, (262373/500000)⟩, ⟨56, false, (472559/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 94, 34, 62, 10], ⟨456, false, (135533/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 32, 94, 95, 97, 48, 9], ⟨468, true, (38079/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [70, 11, 94, 96, 97, 21], ⟨356, true, (43471/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 34, 35, 91, 92, 90, 49], ⟨579, true, (8303/62500)⟩⟩, ⟨.polynomial 65, [90, 40], ⟨58, true, (70567/100000)⟩⟩, ⟨.polynomial 66, [102, 36], ⟨124, true, (8947/12500)⟩⟩, ⟨.polynomial 67, [99, 38], ⟨134, true, (176179/250000)⟩⟩, ⟨.polynomial 68, [113, 110, 5], ⟨48, true, (84579/250000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (84579/250000)⟩, ⟨134, true, (176179/250000)⟩, ⟨124, true, (8947/12500)⟩, ⟨58, true, (70567/100000)⟩, ⟨579, true, (8303/62500)⟩, ⟨356, true, (43471/250000)⟩, ⟨468, true, (38079/250000)⟩, ⟨456, false, (135533/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨48, true, (84579/250000)⟩, ⟨134, true, (176179/250000)⟩, ⟨124, true, (8947/12500)⟩, ⟨58, true, (70567/100000)⟩, ⟨579, true, (8303/62500)⟩, ⟨356, true, (43471/250000)⟩, ⟨468, true, (38079/250000)⟩, ⟨456, false, (135533/500000)⟩, ⟨457, true, (1521/12500)⟩, ⟨456, true, (36599/200000)⟩, ⟨378, true, (183599/1000000)⟩, ⟨167, false, (6081/25000)⟩, ⟨127, false, (492629/1000000)⟩, ⟨146, false, (262373/500000)⟩, ⟨56, false, (472559/1000000)⟩, ⟨478, true, (9453/62500)⟩, ⟨169, true, (93159/500000)⟩, ⟨145, false, (296521/1000000)⟩, ⟨689, true, (14591/50000)⟩, ⟨469, true, (321989/1000000)⟩, ⟨137, true, (30191/100000)⟩, ⟨349, true, (5937/12500)⟩, ⟨258, true, (15267/31250)⟩, ⟨247, true, (145433/500000)⟩, ⟨125, false, (811403/1000000)⟩, ⟨239, true, (442813/1000000)⟩, ⟨69, true, (285907/1000000)⟩, ⟨357, true, (177777/1000000)⟩, ⟨568, true, (51619/200000)⟩, ⟨346, true, (213927/1000000)⟩, ⟨126, true, (51453/200000)⟩, ⟨347, true, (257837/1000000)⟩, ⟨236, true, (132567/1000000)⟩, ⟨149, true, (64047/500000)⟩, ⟨89, true, (177841/250000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨56, true, (148757/500000)⟩, ⟨67, true, (55757/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 23, 24, 26, 28, 31, 32, 33, 34, 37, 38, 41, 42, 43, 45, 50, 51, 67, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [32, 71, 5], ⟨235, true, (399451/1000000)⟩⟩, ⟨.polynomial 70, [73, 72, 10], ⟨245, true, (73799/200000)⟩⟩, ⟨.polynomial 71, [29, 65, 6], ⟨359, true, (3229/8000)⟩⟩, ⟨.polynomial 73, [69, 67, 19], ⟨139, true, (186159/500000)⟩⟩, ⟨.polynomial 74, [14, 67, 59], ⟨389, true, (369599/1000000)⟩⟩, ⟨.polynomial 75, [65, 20, 62], ⟨148, true, (10539/31250)⟩⟩, ⟨.polynomial 77, [64, 10, 62], ⟨569, true, (4982/15625)⟩⟩, ⟨.polynomial 88, [5, 40, 9, 68, 53], ⟨145, true, (129871/1000000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (129871/1000000)⟩, ⟨569, true, (4982/15625)⟩, ⟨148, true, (10539/31250)⟩, ⟨389, true, (369599/1000000)⟩, ⟨139, true, (186159/500000)⟩, ⟨359, true, (3229/8000)⟩, ⟨245, true, (73799/200000)⟩, ⟨235, true, (399451/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 16, [9, 67, 4, 0, 50], ⟨149, true, (6497/50000)⟩⟩, ⟨.polynomial 78, [86, 80, 46, 81, 16], ⟨26, true, (133981/1000000)⟩⟩, ⟨.polynomial 79, [40, 75, 78, 76, 21], ⟨236, true, (133919/1000000)⟩⟩, ⟨.polynomial 80, [83, 39, 82, 17, 18], ⟨268, true, (140807/1000000)⟩⟩, ⟨.polynomial 81, [84, 5, 83, 31, 19], ⟨269, true, (27483/125000)⟩⟩, ⟨.polynomial 24, [44, 68, 76, 28, 53], ⟨479, true, (63223/500000)⟩⟩, ⟨.polynomial 82, [87, 40, 9, 4, 39, 88, 58], ⟨36, true, (133817/1000000)⟩⟩, ⟨.polynomial 89, [16, 85, 75, 14, 35, 13, 39], ⟨347, true, (65963/250000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (65963/250000)⟩, ⟨36, true, (133817/1000000)⟩, ⟨479, true, (63223/500000)⟩, ⟨269, true, (27483/125000)⟩, ⟨268, true, (140807/1000000)⟩, ⟨236, true, (133919/1000000)⟩, ⟨26, true, (133981/1000000)⟩, ⟨149, true, (6497/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 90, [71, 87, 34, 86, 72, 38, 61], ⟨678, true, (107867/1000000)⟩⟩, ⟨.polynomial 34, [18, 85, 77, 6, 37, 89, 60], ⟨126, true, (129143/500000)⟩⟩, ⟨.polynomial 98, [16, 83, 26, 7, 88, 47, 65], ⟨356, true, (175349/1000000)⟩⟩, ⟨.polynomial 35, [21, 84, 79, 8, 42, 85, 31], ⟨346, true, (43063/200000)⟩⟩, ⟨.polynomial 83, [57, 15, 94, 17, 23, 84, 72], ⟨568, true, (65023/250000)⟩⟩, ⟨.polynomial 91, [93, 84, 89, 42, 44, 85, 70], ⟨467, true, (106071/1000000)⟩⟩, ⟨.polynomial 84, [4, 85, 90, 18, 91, 86, 71], ⟨167, true, (116579/1000000)⟩⟩, ⟨.polynomial 85, [4, 83, 81, 24, 88, 15, 36], ⟨357, true, (178989/1000000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (178989/1000000)⟩, ⟨167, true, (116579/1000000)⟩, ⟨467, true, (106071/1000000)⟩, ⟨568, true, (65023/250000)⟩, ⟨346, true, (43063/200000)⟩, ⟨356, true, (175349/1000000)⟩, ⟨126, true, (129143/500000)⟩, ⟨678, true, (107867/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 38, [98, 28, 42, 100, 58, 82, 63], ⟨69, true, (71769/250000)⟩⟩, ⟨.polynomial 86, [23, 81, 96, 11, 97, 29, 32], ⟨279, true, (215559/1000000)⟩⟩, ⟨.polynomial 99, [11, 1, 90], ⟨39, true, (513893/1000000)⟩⟩, ⟨.polynomial 45, [16, 98, 8], ⟨235, true, (100567/250000)⟩⟩, ⟨.polynomial 92, [17, 15, 92], ⟨239, true, (446783/1000000)⟩⟩, ⟨.polynomial 93, [27, 77, 46], ⟨125, false, (804021/1000000)⟩⟩, ⟨.polynomial 49, [102, 98, 8], ⟨247, true, (292071/1000000)⟩⟩, ⟨.polynomial 50, [102, 19, 10], ⟨258, true, (493899/1000000)⟩⟩]
def state31 : List Endpoint := [⟨258, true, (493899/1000000)⟩, ⟨247, true, (292071/1000000)⟩, ⟨125, false, (804021/1000000)⟩, ⟨239, true, (446783/1000000)⟩, ⟨235, true, (100567/250000)⟩, ⟨39, true, (513893/1000000)⟩, ⟨279, true, (215559/1000000)⟩, ⟨69, true, (71769/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨258, true, (493899/1000000)⟩, ⟨247, true, (292071/1000000)⟩, ⟨125, false, (804021/1000000)⟩, ⟨239, true, (446783/1000000)⟩, ⟨235, true, (100567/250000)⟩, ⟨39, true, (513893/1000000)⟩, ⟨279, true, (215559/1000000)⟩, ⟨69, true, (71769/250000)⟩, ⟨357, true, (178989/1000000)⟩, ⟨167, true, (116579/1000000)⟩, ⟨467, true, (106071/1000000)⟩, ⟨568, true, (65023/250000)⟩, ⟨346, true, (43063/200000)⟩, ⟨356, true, (175349/1000000)⟩, ⟨126, true, (129143/500000)⟩, ⟨678, true, (107867/1000000)⟩, ⟨347, true, (65963/250000)⟩, ⟨36, true, (133817/1000000)⟩, ⟨479, true, (63223/500000)⟩, ⟨269, true, (27483/125000)⟩, ⟨268, true, (140807/1000000)⟩, ⟨149, true, (6497/50000)⟩, ⟨145, true, (129871/1000000)⟩, ⟨569, true, (4982/15625)⟩, ⟨148, true, (10539/31250)⟩, ⟨389, true, (369599/1000000)⟩, ⟨139, true, (186159/500000)⟩, ⟨245, true, (73799/200000)⟩, ⟨48, true, (84579/250000)⟩, ⟨134, true, (176179/250000)⟩, ⟨579, true, (8303/62500)⟩, ⟨468, true, (38079/250000)⟩, ⟨456, true, (36599/200000)⟩, ⟨56, false, (472559/1000000)⟩, ⟨89, true, (177841/250000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨56, true, (148757/500000)⟩, ⟨67, true, (55757/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 30, 32, 33, 36, 38, 41, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 94, [70, 6, 30], ⟨259, true, (441407/1000000)⟩⟩, ⟨.polynomial 95, [69, 21, 16], ⟨278, true, (170837/500000)⟩⟩, ⟨.polynomial 96, [18, 65, 20], ⟨349, true, (241649/500000)⟩⟩, ⟨.polynomial 52, [69, 68, 12], ⟨137, true, (302579/1000000)⟩⟩, ⟨.polynomial 55, [64, 14, 13], ⟨146, true, (6313/20000)⟩⟩, ⟨.polynomial 57, [15, 23, 61], ⟨469, true, (325517/1000000)⟩⟩, ⟨.polynomial 59, [21, 62, 61], ⟨689, true, (293867/1000000)⟩⟩, ⟨.polynomial 97, [6, 61], ⟨59, true, (182043/1000000)⟩⟩]
def state32 : List Endpoint := [⟨59, true, (182043/1000000)⟩, ⟨689, true, (293867/1000000)⟩, ⟨469, true, (325517/1000000)⟩, ⟨146, true, (6313/20000)⟩, ⟨137, true, (302579/1000000)⟩, ⟨349, true, (241649/500000)⟩, ⟨278, true, (170837/500000)⟩, ⟨259, true, (441407/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 60, [12, 44], ⟨234, true, (103389/500000)⟩⟩, ⟨.polynomial 62, [0], ⟨123, true, (103389/500000)⟩⟩, ⟨.polynomial 63, [32], ⟨134, false, (870129/1000000)⟩⟩, ⟨.polynomial 63, [40], ⟨145, false, (73821/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 25, 49, 29, 87, 38, 71], ⟨169, true, (18781/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [46, 71, 51, 89, 41, 75, 44], ⟨478, true, (152951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [64, 7, 21, 88, 65, 6], ⟨56, false, (58789/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [51, 47, 86, 87, 63, 37], ⟨146, false, (32767/62500)⟩⟩]
def state33 : List Endpoint := [⟨146, false, (32767/62500)⟩, ⟨56, false, (58789/125000)⟩, ⟨478, true, (152951/1000000)⟩, ⟨169, true, (18781/100000)⟩, ⟨145, false, (73821/250000)⟩, ⟨134, false, (870129/1000000)⟩, ⟨123, true, (103389/500000)⟩, ⟨234, true, (103389/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 76, 85, 17, 64], ⟨127, false, (15357/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 77, 86, 18, 7, 6], ⟨137, false, (93183/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [65, 28, 86, 90, 1, 78], ⟨167, false, (242593/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 37, 25, 20, 92, 86, 44], ⟨378, true, (18517/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 13, 39, 40, 47, 82, 81], ⟨456, true, (92767/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [65, 76, 27, 19, 48, 83, 82], ⟨457, true, (30571/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 88, 34, 57, 10], ⟨456, false, (270643/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 32, 88, 89, 90, 47, 9], ⟨468, true, (3843/25000)⟩⟩]
def state34 : List Endpoint := [⟨468, true, (3843/25000)⟩, ⟨456, false, (270643/1000000)⟩, ⟨457, true, (30571/250000)⟩, ⟨456, true, (92767/500000)⟩, ⟨378, true, (18517/100000)⟩, ⟨167, false, (242593/1000000)⟩, ⟨137, false, (93183/200000)⟩, ⟨127, false, (15357/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 33, 34, 84, 85, 83, 47], ⟨579, true, (66531/500000)⟩⟩, ⟨.polynomial 65, [83, 40], ⟨58, true, (707717/1000000)⟩⟩, ⟨.polynomial 66, [94, 35], ⟨124, true, (716429/1000000)⟩⟩, ⟨.polynomial 67, [92, 37], ⟨134, true, (705921/1000000)⟩⟩, ⟨.polynomial 68, [105, 102, 4], ⟨48, true, (8493/25000)⟩⟩, ⟨.polynomial 70, [101, 100, 8], ⟨245, true, (185767/500000)⟩⟩, ⟨.polynomial 71, [38, 93, 5], ⟨359, true, (405051/1000000)⟩⟩, ⟨.polynomial 73, [97, 95, 18], ⟨139, true, (37381/100000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (37381/100000)⟩, ⟨359, true, (405051/1000000)⟩, ⟨245, true, (185767/500000)⟩, ⟨48, true, (8493/25000)⟩, ⟨134, true, (705921/1000000)⟩, ⟨124, true, (716429/1000000)⟩, ⟨58, true, (707717/1000000)⟩, ⟨579, true, (66531/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨139, true, (37381/100000)⟩, ⟨359, true, (405051/1000000)⟩, ⟨245, true, (185767/500000)⟩, ⟨48, true, (8493/25000)⟩, ⟨134, true, (705921/1000000)⟩, ⟨124, true, (716429/1000000)⟩, ⟨58, true, (707717/1000000)⟩, ⟨579, true, (66531/500000)⟩, ⟨468, true, (3843/25000)⟩, ⟨456, false, (270643/1000000)⟩, ⟨457, true, (30571/250000)⟩, ⟨456, true, (92767/500000)⟩, ⟨378, true, (18517/100000)⟩, ⟨167, false, (242593/1000000)⟩, ⟨127, false, (15357/31250)⟩, ⟨146, false, (32767/62500)⟩, ⟨56, false, (58789/125000)⟩, ⟨478, true, (152951/1000000)⟩, ⟨145, false, (73821/250000)⟩, ⟨689, true, (293867/1000000)⟩, ⟨469, true, (325517/1000000)⟩, ⟨137, true, (302579/1000000)⟩, ⟨349, true, (241649/500000)⟩, ⟨258, true, (493899/1000000)⟩, ⟨247, true, (292071/1000000)⟩, ⟨125, false, (804021/1000000)⟩, ⟨239, true, (446783/1000000)⟩, ⟨235, true, (100567/250000)⟩, ⟨39, true, (513893/1000000)⟩, ⟨69, true, (71769/250000)⟩, ⟨568, true, (65023/250000)⟩, ⟨346, true, (43063/200000)⟩, ⟨126, true, (129143/500000)⟩, ⟨347, true, (65963/250000)⟩, ⟨149, true, (6497/50000)⟩, ⟨89, true, (177841/250000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨56, true, (148757/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 43, 44, 46, 48, 53, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 74, [12, 63, 55], ⟨389, true, (37117/100000)⟩⟩, ⟨.polynomial 75, [61, 18, 58], ⟨148, true, (338951/1000000)⟩⟩, ⟨.polynomial 77, [60, 9, 58], ⟨569, true, (159531/500000)⟩⟩, ⟨.polynomial 88, [5, 37, 8, 64, 49], ⟨145, true, (16387/125000)⟩⟩, ⟨.polynomial 16, [8, 63, 4, 0, 46], ⟨149, true, (130811/1000000)⟩⟩, ⟨.polynomial 78, [82, 76, 43, 77, 14], ⟨26, true, (13419/100000)⟩⟩, ⟨.polynomial 79, [38, 71, 74, 72, 19], ⟨236, true, (33667/250000)⟩⟩, ⟨.polynomial 80, [79, 37, 78, 15, 16], ⟨268, true, (35549/250000)⟩⟩]
def state36 : List Endpoint := [⟨268, true, (35549/250000)⟩, ⟨236, true, (33667/250000)⟩, ⟨26, true, (13419/100000)⟩, ⟨149, true, (130811/1000000)⟩, ⟨145, true, (16387/125000)⟩, ⟨569, true, (159531/500000)⟩, ⟨148, true, (338951/1000000)⟩, ⟨389, true, (37117/100000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 81, [80, 5, 79, 28, 17], ⟨269, true, (110747/500000)⟩⟩, ⟨.polynomial 24, [42, 64, 72, 26, 49], ⟨479, true, (128831/1000000)⟩⟩, ⟨.polynomial 82, [83, 39, 9, 4, 36, 84, 54], ⟨36, true, (134691/1000000)⟩⟩, ⟨.polynomial 89, [15, 81, 71, 38, 32, 13, 36], ⟨347, true, (134001/500000)⟩⟩, ⟨.polynomial 90, [67, 83, 31, 82, 68, 35, 57], ⟨678, true, (108781/1000000)⟩⟩, ⟨.polynomial 34, [17, 81, 73, 6, 34, 85, 56], ⟨126, true, (809/3125)⟩⟩, ⟨.polynomial 98, [16, 79, 24, 7, 84, 45, 61], ⟨356, true, (88343/500000)⟩⟩, ⟨.polynomial 35, [20, 80, 75, 8, 39, 81, 29], ⟨346, true, (216339/1000000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (216339/1000000)⟩, ⟨356, true, (88343/500000)⟩, ⟨126, true, (809/3125)⟩, ⟨678, true, (108781/1000000)⟩, ⟨347, true, (134001/500000)⟩, ⟨36, true, (134691/1000000)⟩, ⟨479, true, (128831/1000000)⟩, ⟨269, true, (110747/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 100, [54, 79, 74, 44, 92, 80, 57], ⟨67, true, (111701/1000000)⟩⟩, ⟨.polynomial 83, [55, 16, 91, 18, 23, 81, 69], ⟨568, true, (4079/15625)⟩⟩, ⟨.polynomial 91, [90, 81, 86, 40, 42, 82, 67], ⟨467, true, (429/4000)⟩⟩, ⟨.polynomial 84, [5, 82, 87, 19, 88, 83, 68], ⟨167, true, (116837/1000000)⟩⟩, ⟨.polynomial 85, [5, 80, 78, 24, 85, 16, 35], ⟨357, true, (179819/1000000)⟩⟩, ⟨.polynomial 38, [95, 28, 40, 97, 56, 79, 60], ⟨69, true, (8989/31250)⟩⟩, ⟨.polynomial 86, [24, 78, 93, 12, 94, 29, 31], ⟨279, true, (108831/500000)⟩⟩, ⟨.polynomial 99, [12, 1, 87], ⟨39, true, (515339/1000000)⟩⟩]
def state38 : List Endpoint := [⟨39, true, (515339/1000000)⟩, ⟨279, true, (108831/500000)⟩, ⟨69, true, (8989/31250)⟩, ⟨357, true, (179819/1000000)⟩, ⟨167, true, (116837/1000000)⟩, ⟨467, true, (429/4000)⟩, ⟨568, true, (4079/15625)⟩, ⟨67, true, (111701/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 43, [100, 7, 82], ⟨56, true, (297701/1000000)⟩⟩, ⟨.polynomial 45, [18, 96, 10], ⟨235, true, (202177/500000)⟩⟩, ⟨.polynomial 92, [19, 17, 90], ⟨239, true, (224581/500000)⟩⟩, ⟨.polynomial 93, [29, 75, 45], ⟨125, false, (160049/200000)⟩⟩, ⟨.polynomial 49, [100, 96, 9], ⟨247, true, (1173/4000)⟩⟩, ⟨.polynomial 50, [100, 21, 11], ⟨258, true, (124063/250000)⟩⟩, ⟨.polynomial 94, [100, 7, 37], ⟨259, true, (110931/250000)⟩⟩, ⟨.polynomial 95, [99, 23, 18], ⟨278, true, (343977/1000000)⟩⟩]
def state39 : List Endpoint := [⟨278, true, (343977/1000000)⟩, ⟨259, true, (110931/250000)⟩, ⟨258, true, (124063/250000)⟩, ⟨247, true, (1173/4000)⟩, ⟨125, false, (160049/200000)⟩, ⟨239, true, (224581/500000)⟩, ⟨235, true, (202177/500000)⟩, ⟨56, true, (297701/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨278, true, (343977/1000000)⟩, ⟨259, true, (110931/250000)⟩, ⟨258, true, (124063/250000)⟩, ⟨247, true, (1173/4000)⟩, ⟨125, false, (160049/200000)⟩, ⟨239, true, (224581/500000)⟩, ⟨235, true, (202177/500000)⟩, ⟨56, true, (297701/1000000)⟩, ⟨39, true, (515339/1000000)⟩, ⟨279, true, (108831/500000)⟩, ⟨69, true, (8989/31250)⟩, ⟨357, true, (179819/1000000)⟩, ⟨167, true, (116837/1000000)⟩, ⟨467, true, (429/4000)⟩, ⟨568, true, (4079/15625)⟩, ⟨67, true, (111701/1000000)⟩, ⟨346, true, (216339/1000000)⟩, ⟨356, true, (88343/500000)⟩, ⟨126, true, (809/3125)⟩, ⟨678, true, (108781/1000000)⟩, ⟨347, true, (134001/500000)⟩, ⟨36, true, (134691/1000000)⟩, ⟨479, true, (128831/1000000)⟩, ⟨269, true, (110747/500000)⟩, ⟨268, true, (35549/250000)⟩, ⟨149, true, (130811/1000000)⟩, ⟨145, true, (16387/125000)⟩, ⟨569, true, (159531/500000)⟩, ⟨148, true, (338951/1000000)⟩, ⟨389, true, (37117/100000)⟩, ⟨139, true, (37381/100000)⟩, ⟨245, true, (185767/500000)⟩, ⟨48, true, (8493/25000)⟩, ⟨134, true, (705921/1000000)⟩, ⟨468, true, (3843/25000)⟩, ⟨456, true, (92767/500000)⟩, ⟨56, false, (58789/125000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 34, 35, 36, 40, 43, 48, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 96, [20, 63, 22], ⟨349, true, (489833/1000000)⟩⟩, ⟨.polynomial 52, [67, 66, 13], ⟨137, true, (302837/1000000)⟩⟩, ⟨.polynomial 55, [62, 15, 14], ⟨146, true, (317087/1000000)⟩⟩, ⟨.polynomial 57, [16, 25, 59], ⟨469, true, (329081/1000000)⟩⟩, ⟨.polynomial 59, [23, 60, 59], ⟨689, true, (294781/1000000)⟩⟩, ⟨.polynomial 97, [6, 59], ⟨59, true, (182999/1000000)⟩⟩, ⟨.polynomial 60, [12, 44], ⟨234, true, (4157/20000)⟩⟩, ⟨.polynomial 62, [0], ⟨123, true, (4157/20000)⟩⟩]
def state40 : List Endpoint := [⟨123, true, (4157/20000)⟩, ⟨234, true, (4157/20000)⟩, ⟨59, true, (182999/1000000)⟩, ⟨689, true, (294781/1000000)⟩, ⟨469, true, (329081/1000000)⟩, ⟨146, true, (317087/1000000)⟩, ⟨137, true, (302837/1000000)⟩, ⟨349, true, (489833/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [34], ⟨134, false, (108613/125000)⟩⟩, ⟨.polynomial 63, [42], ⟨145, false, (294079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 27, 17, 31, 85, 40, 69], ⟨169, true, (188377/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [47, 69, 26, 87, 43, 73, 45], ⟨478, true, (153793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [62, 7, 22, 86, 63, 6], ⟨56, false, (29331/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [51, 48, 84, 85, 61, 39], ⟨146, false, (524043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [62, 74, 83, 17, 62], ⟨127, false, (98049/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 75, 84, 18, 7, 6], ⟨137, false, (92789/200000)⟩⟩]
def state41 : List Endpoint := [⟨137, false, (92789/200000)⟩, ⟨127, false, (98049/200000)⟩, ⟨146, false, (524043/1000000)⟩, ⟨56, false, (29331/62500)⟩, ⟨478, true, (153793/1000000)⟩, ⟨169, true, (188377/1000000)⟩, ⟨145, false, (294079/1000000)⟩, ⟨134, false, (108613/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 1,7, false⟩, [63, 29, 84, 88, 1, 76], ⟨167, false, (241959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 39, 26, 20, 90, 84, 46], ⟨378, true, (186067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 13, 41, 42, 49, 80, 79], ⟨456, true, (46669/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 74, 28, 19, 50, 81, 80], ⟨457, true, (122553/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 86, 36, 57, 10], ⟨456, false, (270281/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 33, 86, 87, 88, 49, 9], ⟨468, true, (19311/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 34, 35, 82, 83, 81, 49], ⟨579, true, (66559/500000)⟩⟩, ⟨.polynomial 65, [81, 42], ⟨58, true, (708631/1000000)⟩⟩]
def state42 : List Endpoint := [⟨58, true, (708631/1000000)⟩, ⟨579, true, (66559/500000)⟩, ⟨468, true, (19311/125000)⟩, ⟨456, false, (270281/1000000)⟩, ⟨457, true, (122553/1000000)⟩, ⟨456, true, (46669/250000)⟩, ⟨378, true, (186067/1000000)⟩, ⟨167, false, (241959/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [39, 80], ⟨89, true, (711551/1000000)⟩⟩, ⟨.polynomial 66, [93, 37], ⟨124, true, (716687/1000000)⟩⟩, ⟨.polynomial 67, [91, 39], ⟨134, true, (7071/10000)⟩⟩, ⟨.polynomial 68, [104, 101, 5], ⟨48, true, (42561/125000)⟩⟩, ⟨.polynomial 70, [100, 99, 9], ⟨245, true, (93169/250000)⟩⟩, ⟨.polynomial 71, [40, 92, 6], ⟨359, true, (405937/1000000)⟩⟩, ⟨.polynomial 73, [96, 94, 19], ⟨139, true, (374377/1000000)⟩⟩, ⟨.polynomial 74, [13, 94, 86], ⟨389, true, (372067/1000000)⟩⟩]
def state43 : List Endpoint := [⟨389, true, (372067/1000000)⟩, ⟨139, true, (374377/1000000)⟩, ⟨359, true, (405937/1000000)⟩, ⟨245, true, (93169/250000)⟩, ⟨48, true, (42561/125000)⟩, ⟨134, true, (7071/10000)⟩, ⟨124, true, (716687/1000000)⟩, ⟨89, true, (711551/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨389, true, (372067/1000000)⟩, ⟨139, true, (374377/1000000)⟩, ⟨359, true, (405937/1000000)⟩, ⟨245, true, (93169/250000)⟩, ⟨48, true, (42561/125000)⟩, ⟨134, true, (7071/10000)⟩, ⟨124, true, (716687/1000000)⟩, ⟨89, true, (711551/1000000)⟩, ⟨58, true, (708631/1000000)⟩, ⟨579, true, (66559/500000)⟩, ⟨468, true, (19311/125000)⟩, ⟨456, false, (270281/1000000)⟩, ⟨457, true, (122553/1000000)⟩, ⟨456, true, (46669/250000)⟩, ⟨167, false, (241959/1000000)⟩, ⟨127, false, (98049/200000)⟩, ⟨146, false, (524043/1000000)⟩, ⟨56, false, (29331/62500)⟩, ⟨478, true, (153793/1000000)⟩, ⟨145, false, (294079/1000000)⟩, ⟨689, true, (294781/1000000)⟩, ⟨469, true, (329081/1000000)⟩, ⟨137, true, (302837/1000000)⟩, ⟨349, true, (489833/1000000)⟩, ⟨258, true, (124063/250000)⟩, ⟨247, true, (1173/4000)⟩, ⟨125, false, (160049/200000)⟩, ⟨239, true, (224581/500000)⟩, ⟨235, true, (202177/500000)⟩, ⟨56, true, (297701/1000000)⟩, ⟨39, true, (515339/1000000)⟩, ⟨69, true, (8989/31250)⟩, ⟨568, true, (4079/15625)⟩, ⟨346, true, (216339/1000000)⟩, ⟨126, true, (809/3125)⟩, ⟨347, true, (134001/500000)⟩, ⟨149, true, (130811/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 27, 28, 30, 31, 34, 35, 36, 37, 38, 39, 40, 42, 46, 48, 50, 52, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 75, [60, 18, 57], ⟨148, true, (339793/1000000)⟩⟩, ⟨.polynomial 77, [59, 10, 57], ⟨569, true, (159559/500000)⟩⟩, ⟨.polynomial 88, [5, 38, 8, 63, 48], ⟨145, true, (131663/1000000)⟩⟩, ⟨.polynomial 16, [8, 62, 4, 0, 45], ⟨149, true, (131263/1000000)⟩⟩, ⟨.polynomial 78, [81, 75, 33, 76, 15], ⟨26, true, (67217/500000)⟩⟩, ⟨.polynomial 79, [39, 70, 73, 71, 19], ⟨236, true, (135249/1000000)⟩⟩, ⟨.polynomial 80, [78, 38, 77, 16, 17], ⟨268, true, (142983/1000000)⟩⟩, ⟨.polynomial 81, [79, 5, 78, 28, 18], ⟨269, true, (55759/250000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (55759/250000)⟩, ⟨268, true, (142983/1000000)⟩, ⟨236, true, (135249/1000000)⟩, ⟨26, true, (67217/500000)⟩, ⟨149, true, (131263/1000000)⟩, ⟨145, true, (131663/1000000)⟩, ⟨569, true, (159559/500000)⟩, ⟨148, true, (339793/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 24, [43, 63, 71, 26, 48], ⟨479, true, (65187/500000)⟩⟩, ⟨.polynomial 82, [82, 40, 9, 4, 36, 83, 53], ⟨36, true, (27049/200000)⟩⟩, ⟨.polynomial 89, [15, 80, 70, 38, 32, 13, 36], ⟨347, true, (135099/500000)⟩⟩, ⟨.polynomial 90, [66, 82, 31, 81, 67, 35, 56], ⟨678, true, (21837/200000)⟩⟩, ⟨.polynomial 34, [17, 80, 72, 6, 34, 84, 55], ⟨126, true, (259337/1000000)⟩⟩, ⟨.polynomial 98, [16, 78, 25, 7, 83, 46, 60], ⟨356, true, (88727/500000)⟩⟩, ⟨.polynomial 35, [20, 79, 74, 8, 39, 80, 29], ⟨346, true, (217243/1000000)⟩⟩, ⟨.polynomial 100, [44, 78, 73, 45, 91, 79, 56], ⟨67, true, (111903/1000000)⟩⟩]
def state45 : List Endpoint := [⟨67, true, (111903/1000000)⟩, ⟨346, true, (217243/1000000)⟩, ⟨356, true, (88727/500000)⟩, ⟨126, true, (259337/1000000)⟩, ⟨678, true, (21837/200000)⟩, ⟨347, true, (135099/500000)⟩, ⟨36, true, (27049/200000)⟩, ⟨479, true, (65187/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 83, [45, 16, 90, 18, 24, 80, 68], ⟨568, true, (261671/1000000)⟩⟩, ⟨.polynomial 91, [89, 80, 85, 40, 42, 81, 66], ⟨467, true, (108203/1000000)⟩⟩, ⟨.polynomial 84, [5, 81, 86, 19, 87, 82, 67], ⟨167, true, (29241/250000)⟩⟩, ⟨.polynomial 85, [5, 79, 77, 24, 84, 16, 35], ⟨357, true, (22543/125000)⟩⟩, ⟨.polynomial 38, [94, 29, 40, 96, 27, 78, 59], ⟨69, true, (14397/50000)⟩⟩, ⟨.polynomial 86, [24, 77, 92, 12, 93, 30, 32], ⟨279, true, (13681/62500)⟩⟩, ⟨.polynomial 99, [12, 1, 86], ⟨39, true, (103237/200000)⟩⟩, ⟨.polynomial 43, [99, 7, 81], ⟨56, true, (297903/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (297903/1000000)⟩, ⟨39, true, (103237/200000)⟩, ⟨279, true, (13681/62500)⟩, ⟨69, true, (14397/50000)⟩, ⟨357, true, (22543/125000)⟩, ⟨167, true, (29241/250000)⟩, ⟨467, true, (108203/1000000)⟩, ⟨568, true, (261671/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [18, 95, 10], ⟨235, true, (405703/1000000)⟩⟩, ⟨.polynomial 92, [19, 17, 89], ⟨239, true, (90257/200000)⟩⟩, ⟨.polynomial 93, [29, 74, 45], ⟨125, false, (398949/500000)⟩⟩, ⟨.polynomial 49, [99, 95, 9], ⟨247, true, (294203/1000000)⟩⟩, ⟨.polynomial 50, [99, 21, 11], ⟨258, true, (248827/500000)⟩⟩, ⟨.polynomial 94, [99, 7, 38], ⟨259, true, (222507/500000)⟩⟩, ⟨.polynomial 95, [98, 23, 18], ⟨278, true, (21573/62500)⟩⟩, ⟨.polynomial 96, [20, 94, 22], ⟨349, true, (123393/250000)⟩⟩]
def state47 : List Endpoint := [⟨349, true, (123393/250000)⟩, ⟨278, true, (21573/62500)⟩, ⟨259, true, (222507/500000)⟩, ⟨258, true, (248827/500000)⟩, ⟨247, true, (294203/1000000)⟩, ⟨125, false, (398949/500000)⟩, ⟨239, true, (90257/200000)⟩, ⟨235, true, (405703/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨349, true, (123393/250000)⟩, ⟨278, true, (21573/62500)⟩, ⟨259, true, (222507/500000)⟩, ⟨258, true, (248827/500000)⟩, ⟨247, true, (294203/1000000)⟩, ⟨125, false, (398949/500000)⟩, ⟨239, true, (90257/200000)⟩, ⟨235, true, (405703/1000000)⟩, ⟨56, true, (297903/1000000)⟩, ⟨39, true, (103237/200000)⟩, ⟨279, true, (13681/62500)⟩, ⟨69, true, (14397/50000)⟩, ⟨357, true, (22543/125000)⟩, ⟨167, true, (29241/250000)⟩, ⟨467, true, (108203/1000000)⟩, ⟨568, true, (261671/1000000)⟩, ⟨67, true, (111903/1000000)⟩, ⟨346, true, (217243/1000000)⟩, ⟨356, true, (88727/500000)⟩, ⟨678, true, (21837/200000)⟩, ⟨347, true, (135099/500000)⟩, ⟨36, true, (27049/200000)⟩, ⟨479, true, (65187/500000)⟩, ⟨269, true, (55759/250000)⟩, ⟨268, true, (142983/1000000)⟩, ⟨149, true, (131263/1000000)⟩, ⟨145, true, (131663/1000000)⟩, ⟨569, true, (159559/500000)⟩, ⟨148, true, (339793/1000000)⟩, ⟨389, true, (372067/1000000)⟩, ⟨139, true, (374377/1000000)⟩, ⟨245, true, (93169/250000)⟩, ⟨48, true, (42561/125000)⟩, ⟨134, true, (7071/10000)⟩, ⟨468, true, (19311/125000)⟩, ⟨456, true, (46669/250000)⟩, ⟨56, false, (29331/62500)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 35, 36, 37, 42, 45, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 52, [66, 65, 13], ⟨137, true, (75741/250000)⟩⟩, ⟨.polynomial 55, [61, 15, 14], ⟨146, true, (318167/1000000)⟩⟩, ⟨.polynomial 57, [16, 24, 58], ⟨469, true, (331577/1000000)⟩⟩, ⟨.polynomial 59, [22, 59, 58], ⟨689, true, (59037/200000)⟩⟩, ⟨.polynomial 97, [6, 58], ⟨59, true, (183531/1000000)⟩⟩, ⟨.polynomial 60, [12, 43], ⟨234, true, (6517/31250)⟩⟩, ⟨.polynomial 62, [0], ⟨123, true, (6517/31250)⟩⟩, ⟨.polynomial 63, [33], ⟨134, false, (868337/1000000)⟩⟩]
def state48 : List Endpoint := [⟨134, false, (868337/1000000)⟩, ⟨123, true, (6517/31250)⟩, ⟨234, true, (6517/31250)⟩, ⟨59, true, (183531/1000000)⟩, ⟨689, true, (59037/200000)⟩, ⟨469, true, (331577/1000000)⟩, ⟨146, true, (318167/1000000)⟩, ⟨137, true, (75741/250000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 63, [41], ⟨145, false, (2929/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 27, 17, 30, 84, 39, 68], ⟨169, true, (94317/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [46, 68, 26, 86, 42, 72, 44], ⟨478, true, (154229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [61, 7, 22, 85, 62, 6], ⟨56, false, (117209/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [50, 47, 83, 84, 60, 38], ⟨146, false, (523937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 73, 82, 17, 61], ⟨127, false, (122323/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 74, 83, 18, 7, 6], ⟨137, false, (462611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [61, 37, 25, 19, 88, 82, 44], ⟨378, true, (186671/1000000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (186671/1000000)⟩, ⟨137, false, (462611/1000000)⟩, ⟨127, false, (122323/250000)⟩, ⟨146, false, (523937/1000000)⟩, ⟨56, false, (117209/250000)⟩, ⟨478, true, (154229/1000000)⟩, ⟨169, true, (94317/500000)⟩, ⟨145, false, (2929/10000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [60, 12, 39, 40, 47, 78, 77], ⟨456, true, (187189/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [61, 72, 27, 18, 48, 79, 78], ⟨457, true, (61337/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 16, 84, 35, 55, 9], ⟨456, false, (5399/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 32, 84, 85, 86, 47, 8], ⟨468, true, (77461/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 33, 34, 80, 81, 79, 47], ⟨579, true, (8321/62500)⟩⟩, ⟨.polynomial 65, [79, 40], ⟨58, true, (141807/200000)⟩⟩, ⟨.polynomial 0, [38, 78], ⟨89, true, (711753/1000000)⟩⟩, ⟨.polynomial 66, [91, 36], ⟨124, true, (358407/500000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (358407/500000)⟩, ⟨89, true, (711753/1000000)⟩, ⟨58, true, (141807/200000)⟩, ⟨579, true, (8321/62500)⟩, ⟨468, true, (77461/500000)⟩, ⟨456, false, (5399/20000)⟩, ⟨457, true, (61337/500000)⟩, ⟨456, true, (187189/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 67, [89, 38], ⟨134, true, (708053/1000000)⟩⟩, ⟨.polynomial 68, [102, 99, 5], ⟨48, true, (170461/500000)⟩⟩, ⟨.polynomial 70, [98, 97, 9], ⟨245, true, (373189/1000000)⟩⟩, ⟨.polynomial 71, [39, 90, 6], ⟨359, true, (5081/12500)⟩⟩, ⟨.polynomial 73, [94, 92, 18], ⟨139, true, (187317/500000)⟩⟩, ⟨.polynomial 74, [13, 92, 84], ⟨389, true, (372671/1000000)⟩⟩, ⟨.polynomial 75, [90, 19, 87], ⟨148, true, (340229/1000000)⟩⟩, ⟨.polynomial 77, [89, 10, 87], ⟨569, true, (9973/31250)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (9973/31250)⟩, ⟨148, true, (340229/1000000)⟩, ⟨389, true, (372671/1000000)⟩, ⟨139, true, (187317/500000)⟩, ⟨359, true, (5081/12500)⟩, ⟨245, true, (373189/1000000)⟩, ⟨48, true, (170461/500000)⟩, ⟨134, true, (708053/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨569, true, (9973/31250)⟩, ⟨148, true, (340229/1000000)⟩, ⟨389, true, (372671/1000000)⟩, ⟨139, true, (187317/500000)⟩, ⟨359, true, (5081/12500)⟩, ⟨245, true, (373189/1000000)⟩, ⟨48, true, (170461/500000)⟩, ⟨134, true, (708053/1000000)⟩, ⟨124, true, (358407/500000)⟩, ⟨89, true, (711753/1000000)⟩, ⟨58, true, (141807/200000)⟩, ⟨579, true, (8321/62500)⟩, ⟨468, true, (77461/500000)⟩, ⟨456, false, (5399/20000)⟩, ⟨457, true, (61337/500000)⟩, ⟨127, false, (122323/250000)⟩, ⟨146, false, (523937/1000000)⟩, ⟨56, false, (117209/250000)⟩, ⟨478, true, (154229/1000000)⟩, ⟨689, true, (59037/200000)⟩, ⟨469, true, (331577/1000000)⟩, ⟨137, true, (75741/250000)⟩, ⟨349, true, (123393/250000)⟩, ⟨258, true, (248827/500000)⟩, ⟨247, true, (294203/1000000)⟩, ⟨125, false, (398949/500000)⟩, ⟨239, true, (90257/200000)⟩, ⟨235, true, (405703/1000000)⟩, ⟨56, true, (297903/1000000)⟩, ⟨39, true, (103237/200000)⟩, ⟨69, true, (14397/50000)⟩, ⟨568, true, (261671/1000000)⟩, ⟨346, true, (217243/1000000)⟩, ⟨356, true, (88727/500000)⟩, ⟨347, true, (135099/500000)⟩, ⟨149, true, (131263/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨578, false, (1449114321/3937562500)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 28, 29, 31, 32, 35, 36, 37, 38, 39, 40, 41, 43, 47, 49, 50, 52, 57, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 88, [5, 35, 8, 60, 45], ⟨145, true, (26389/200000)⟩⟩, ⟨.polynomial 16, [8, 59, 4, 0, 42], ⟨149, true, (32881/250000)⟩⟩, ⟨.polynomial 78, [78, 72, 30, 73, 15], ⟨26, true, (134669/1000000)⟩⟩, ⟨.polynomial 101, [74, 36, 73, 35, 16], ⟨236, true, (16997/125000)⟩⟩, ⟨.polynomial 80, [75, 35, 74, 16, 17], ⟨268, true, (143519/1000000)⟩⟩, ⟨.polynomial 81, [76, 5, 75, 25, 18], ⟨269, true, (8967/40000)⟩⟩, ⟨.polynomial 24, [40, 60, 68, 24, 45], ⟨479, true, (32797/250000)⟩⟩, ⟨.polynomial 82, [79, 37, 9, 4, 33, 80, 50], ⟨36, true, (67847/500000)⟩⟩]
def state52 : List Endpoint := [⟨36, true, (67847/500000)⟩, ⟨479, true, (32797/250000)⟩, ⟨269, true, (8967/40000)⟩, ⟨268, true, (143519/1000000)⟩, ⟨236, true, (16997/125000)⟩, ⟨26, true, (134669/1000000)⟩, ⟨149, true, (32881/250000)⟩, ⟨145, true, (26389/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 89, [15, 77, 67, 35, 29, 13, 33], ⟨347, true, (67879/250000)⟩⟩, ⟨.polynomial 90, [63, 79, 28, 78, 64, 32, 53], ⟨678, true, (3419/31250)⟩⟩, ⟨.polynomial 34, [17, 77, 69, 6, 31, 81, 52], ⟨126, true, (129873/500000)⟩⟩, ⟨.polynomial 98, [16, 75, 25, 7, 80, 43, 57], ⟨356, true, (35609/200000)⟩⟩, ⟨.polynomial 35, [20, 76, 71, 8, 36, 77, 27], ⟨346, true, (218009/1000000)⟩⟩, ⟨.polynomial 100, [41, 75, 70, 42, 88, 76, 53], ⟨67, true, (3501/31250)⟩⟩, ⟨.polynomial 83, [42, 16, 87, 18, 24, 77, 65], ⟨568, true, (26209/100000)⟩⟩, ⟨.polynomial 91, [86, 77, 82, 37, 39, 78, 63], ⟨467, true, (54391/500000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (54391/500000)⟩, ⟨568, true, (26209/100000)⟩, ⟨67, true, (3501/31250)⟩, ⟨346, true, (218009/1000000)⟩, ⟨356, true, (35609/200000)⟩, ⟨126, true, (129873/500000)⟩, ⟨678, true, (3419/31250)⟩, ⟨347, true, (67879/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 84, [5, 78, 83, 19, 84, 79, 64], ⟨167, true, (58523/500000)⟩⟩, ⟨.polynomial 85, [5, 76, 74, 24, 81, 16, 33], ⟨357, true, (5647/31250)⟩⟩, ⟨.polynomial 38, [91, 29, 37, 93, 27, 75, 56], ⟨69, true, (144049/500000)⟩⟩, ⟨.polynomial 86, [24, 74, 89, 12, 90, 30, 32], ⟨279, true, (54907/250000)⟩⟩, ⟨.polynomial 99, [12, 1, 83], ⟨39, true, (64599/125000)⟩⟩, ⟨.polynomial 43, [96, 7, 78], ⟨56, true, (18627/62500)⟩⟩, ⟨.polynomial 45, [18, 92, 10], ⟨235, true, (407021/1000000)⟩⟩, ⟨.polynomial 102, [70, 94, 12], ⟨146, false, (523749/1000000)⟩⟩]
def state54 : List Endpoint := [⟨146, false, (523749/1000000)⟩, ⟨235, true, (407021/1000000)⟩, ⟨56, true, (18627/62500)⟩, ⟨39, true, (64599/125000)⟩, ⟨279, true, (54907/250000)⟩, ⟨69, true, (144049/500000)⟩, ⟨357, true, (5647/31250)⟩, ⟨167, true, (58523/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 49, [95, 91, 8], ⟨247, true, (147391/500000)⟩⟩, ⟨.polynomial 50, [95, 20, 10], ⟨258, true, (498609/1000000)⟩⟩, ⟨.polynomial 94, [95, 6, 37], ⟨259, true, (111441/250000)⟩⟩, ⟨.polynomial 95, [94, 22, 17], ⟨278, true, (345927/1000000)⟩⟩, ⟨.polynomial 96, [19, 90, 21], ⟨349, true, (61963/125000)⟩⟩, ⟨.polynomial 52, [94, 93, 12], ⟨137, true, (151523/500000)⟩⟩, ⟨.polynomial 55, [89, 14, 13], ⟨146, true, (79707/250000)⟩⟩, ⟨.polynomial 59, [21, 86, 85], ⟨689, true, (18463/62500)⟩⟩]
def state55 : List Endpoint := [⟨689, true, (18463/62500)⟩, ⟨146, true, (79707/250000)⟩, ⟨137, true, (151523/500000)⟩, ⟨349, true, (61963/125000)⟩, ⟨278, true, (345927/1000000)⟩, ⟨259, true, (111441/250000)⟩, ⟨258, true, (498609/1000000)⟩, ⟨247, true, (147391/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨689, true, (18463/62500)⟩, ⟨146, true, (79707/250000)⟩, ⟨137, true, (151523/500000)⟩, ⟨349, true, (61963/125000)⟩, ⟨278, true, (345927/1000000)⟩, ⟨259, true, (111441/250000)⟩, ⟨258, true, (498609/1000000)⟩, ⟨247, true, (147391/500000)⟩, ⟨146, false, (523749/1000000)⟩, ⟨235, true, (407021/1000000)⟩, ⟨56, true, (18627/62500)⟩, ⟨39, true, (64599/125000)⟩, ⟨279, true, (54907/250000)⟩, ⟨69, true, (144049/500000)⟩, ⟨357, true, (5647/31250)⟩, ⟨167, true, (58523/500000)⟩, ⟨467, true, (54391/500000)⟩, ⟨568, true, (26209/100000)⟩, ⟨67, true, (3501/31250)⟩, ⟨346, true, (218009/1000000)⟩, ⟨356, true, (35609/200000)⟩, ⟨678, true, (3419/31250)⟩, ⟨347, true, (67879/250000)⟩, ⟨36, true, (67847/500000)⟩, ⟨479, true, (32797/250000)⟩, ⟨269, true, (8967/40000)⟩, ⟨268, true, (143519/1000000)⟩, ⟨149, true, (32881/250000)⟩, ⟨145, true, (26389/200000)⟩, ⟨569, true, (9973/31250)⟩, ⟨148, true, (340229/1000000)⟩, ⟨389, true, (372671/1000000)⟩, ⟨139, true, (187317/500000)⟩, ⟨245, true, (373189/1000000)⟩, ⟨48, true, (170461/500000)⟩, ⟨134, true, (708053/1000000)⟩, ⟨468, true, (77461/500000)⟩, ⟨56, false, (117209/250000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (4714861373183/7843750000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 37, 38, 39, 44, 49, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 97, [5, 53], ⟨59, true, (1149/6250)⟩⟩, ⟨.polynomial 60, [10, 40], ⟨234, true, (209221/1000000)⟩⟩, ⟨.polynomial 62, [0], ⟨123, true, (209221/1000000)⟩⟩, ⟨.polynomial 63, [31], ⟨134, false, (173611/200000)⟩⟩, ⟨.polynomial 63, [39], ⟨145, false, (291947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 25, 15, 28, 79, 37, 63], ⟨169, true, (188763/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 63, 24, 81, 40, 67, 42], ⟨478, true, (154461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [56, 7, 20, 80, 57, 6], ⟨56, false, (23429/50000)⟩⟩]
def state56 : List Endpoint := [⟨56, false, (23429/50000)⟩, ⟨478, true, (154461/1000000)⟩, ⟨169, true, (188763/1000000)⟩, ⟨145, false, (291947/1000000)⟩, ⟨134, false, (173611/200000)⟩, ⟨123, true, (209221/1000000)⟩, ⟨234, true, (209221/1000000)⟩, ⟨59, true, (1149/6250)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 67, 76, 15, 55], ⟨127, false, (488713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [56, 68, 77, 16, 6, 5], ⟨137, false, (28863/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 34, 22, 17, 82, 76, 41], ⟨378, true, (93529/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 11, 36, 37, 44, 72, 71], ⟨456, true, (187433/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 66, 24, 16, 45, 73, 72], ⟨457, true, (122729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 14, 78, 32, 51, 8], ⟨456, false, (33711/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 29, 78, 79, 80, 44, 7], ⟨468, true, (38791/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [23, 30, 31, 74, 75, 73, 44], ⟨579, true, (66577/500000)⟩⟩]
def state57 : List Endpoint := [⟨579, true, (66577/500000)⟩, ⟨468, true, (38791/250000)⟩, ⟨456, false, (33711/125000)⟩, ⟨457, true, (122729/1000000)⟩, ⟨456, true, (187433/1000000)⟩, ⟨378, true, (93529/500000)⟩, ⟨137, false, (28863/62500)⟩, ⟨127, false, (488713/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨579, true, (66577/500000)⟩, ⟨468, true, (38791/250000)⟩, ⟨456, false, (33711/125000)⟩, ⟨457, true, (122729/1000000)⟩, ⟨456, true, (187433/1000000)⟩, ⟨378, true, (93529/500000)⟩, ⟨127, false, (488713/1000000)⟩, ⟨56, false, (23429/50000)⟩, ⟨478, true, (154461/1000000)⟩, ⟨169, true, (188763/1000000)⟩, ⟨689, true, (18463/62500)⟩, ⟨137, true, (151523/500000)⟩, ⟨349, true, (61963/125000)⟩, ⟨258, true, (498609/1000000)⟩, ⟨247, true, (147391/500000)⟩, ⟨146, false, (523749/1000000)⟩, ⟨56, true, (18627/62500)⟩, ⟨39, true, (64599/125000)⟩, ⟨357, true, (5647/31250)⟩, ⟨167, true, (58523/500000)⟩, ⟨467, true, (54391/500000)⟩, ⟨568, true, (26209/100000)⟩, ⟨346, true, (218009/1000000)⟩, ⟨356, true, (35609/200000)⟩, ⟨678, true, (3419/31250)⟩, ⟨347, true, (67879/250000)⟩, ⟨149, true, (32881/250000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨378, false, (24070224333/80000000000)⟩, ⟨359, false, (189/251)⟩, ⟨347, false, (25872647341/63001000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨247, false, (201851351331677/502000000000000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 16, 18, 19, 22, 23, 24, 26, 27, 30, 31, 32, 33, 35, 36, 37, 38, 43, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 65, [41, 24], ⟨58, true, (354629/500000)⟩⟩, ⟨.polynomial 66, [52, 20], ⟨124, true, (22403/31250)⟩⟩, ⟨.polynomial 67, [50, 22], ⟨134, true, (88579/125000)⟩⟩, ⟨.polynomial 68, [62, 60, 4], ⟨48, true, (85291/250000)⟩⟩, ⟨.polynomial 70, [59, 58, 8], ⟨245, true, (373433/1000000)⟩⟩, ⟨.polynomial 71, [23, 51, 5], ⟨359, true, (203429/500000)⟩⟩, ⟨.polynomial 73, [55, 53, 15], ⟨139, true, (374763/1000000)⟩⟩, ⟨.polynomial 74, [12, 53, 45], ⟨389, true, (186529/500000)⟩⟩]
def state58 : List Endpoint := [⟨389, true, (186529/500000)⟩, ⟨139, true, (374763/1000000)⟩, ⟨359, true, (203429/500000)⟩, ⟨245, true, (373433/1000000)⟩, ⟨48, true, (85291/250000)⟩, ⟨134, true, (88579/125000)⟩, ⟨124, true, (22403/31250)⟩, ⟨58, true, (354629/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 75, [51, 16, 48], ⟨148, true, (340461/1000000)⟩⟩, ⟨.polynomial 77, [50, 9, 48], ⟨569, true, (159577/500000)⟩⟩, ⟨.polynomial 88, [5, 36, 8, 54, 43], ⟨145, true, (66051/500000)⟩⟩, ⟨.polynomial 101, [66, 34, 65, 33, 13], ⟨236, true, (2134/15625)⟩⟩, ⟨.polynomial 80, [67, 33, 66, 13, 14], ⟨268, true, (143887/1000000)⟩⟩, ⟨.polynomial 24, [38, 51, 59, 21, 42], ⟨479, true, (131667/1000000)⟩⟩, ⟨.polynomial 90, [52, 68, 24, 67, 53, 27, 46], ⟨678, true, (109553/1000000)⟩⟩, ⟨.polynomial 34, [12, 66, 58, 3, 26, 70, 46], ⟨126, true, (4063/15625)⟩⟩]
def state59 : List Endpoint := [⟨126, true, (4063/15625)⟩, ⟨678, true, (109553/1000000)⟩, ⟨479, true, (131667/1000000)⟩, ⟨268, true, (143887/1000000)⟩, ⟨236, true, (2134/15625)⟩, ⟨145, true, (66051/500000)⟩, ⟨569, true, (159577/500000)⟩, ⟨148, true, (340461/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 98, [11, 64, 19, 4, 69, 38, 50], ⟨356, true, (2231/12500)⟩⟩, ⟨.polynomial 35, [15, 65, 60, 5, 31, 66, 23], ⟨346, true, (218507/1000000)⟩⟩, ⟨.polynomial 100, [34, 64, 59, 35, 76, 65, 48], ⟨67, true, (112123/1000000)⟩⟩, ⟨.polynomial 83, [35, 11, 76, 13, 18, 66, 56], ⟨568, true, (131179/500000)⟩⟩, ⟨.polynomial 91, [75, 66, 71, 32, 34, 67, 56], ⟨467, true, (109117/1000000)⟩⟩, ⟨.polynomial 84, [5, 67, 72, 14, 73, 68, 57], ⟨167, true, (117097/1000000)⟩⟩, ⟨.polynomial 85, [5, 65, 63, 19, 70, 11, 37], ⟨357, true, (180977/1000000)⟩⟩, ⟨.polynomial 86, [18, 62, 77, 9, 78, 23, 25], ⟨279, true, (220097/1000000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (220097/1000000)⟩, ⟨357, true, (180977/1000000)⟩, ⟨167, true, (117097/1000000)⟩, ⟨467, true, (109117/1000000)⟩, ⟨568, true, (131179/500000)⟩, ⟨67, true, (112123/1000000)⟩, ⟨346, true, (218507/1000000)⟩, ⟨356, true, (2231/12500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨279, true, (220097/1000000)⟩, ⟨357, true, (180977/1000000)⟩, ⟨167, true, (117097/1000000)⟩, ⟨467, true, (109117/1000000)⟩, ⟨568, true, (131179/500000)⟩, ⟨67, true, (112123/1000000)⟩, ⟨346, true, (218507/1000000)⟩, ⟨356, true, (2231/12500)⟩, ⟨126, true, (4063/15625)⟩, ⟨678, true, (109553/1000000)⟩, ⟨479, true, (131667/1000000)⟩, ⟨268, true, (143887/1000000)⟩, ⟨236, true, (2134/15625)⟩, ⟨145, true, (66051/500000)⟩, ⟨569, true, (159577/500000)⟩, ⟨148, true, (340461/1000000)⟩, ⟨389, true, (186529/500000)⟩, ⟨48, true, (85291/250000)⟩, ⟨134, true, (88579/125000)⟩, ⟨468, true, (38791/250000)⟩, ⟨56, false, (23429/50000)⟩, ⟨345, false, (153/500)⟩, ⟨245, false, (248573/500000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (626604258433/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 25, 31, 51, 52, 56, 57, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 43, [46, 5, 29], ⟨56, true, (298123/1000000)⟩⟩, ⟨.polynomial 45, [13, 43, 8], ⟨235, true, (51007/125000)⟩⟩, ⟨.polynomial 102, [27, 45, 10], ⟨146, false, (523463/1000000)⟩⟩, ⟨.polynomial 49, [46, 42, 6], ⟨247, true, (295117/1000000)⟩⟩, ⟨.polynomial 50, [46, 15, 8], ⟨258, true, (99849/200000)⟩⟩, ⟨.polynomial 55, [36, 8, 7], ⟨146, true, (159607/500000)⟩⟩, ⟨.polynomial 59, [15, 34, 33], ⟨689, true, (295553/1000000)⟩⟩, ⟨.polynomial 60, [5, 29], ⟨234, true, (209753/1000000)⟩⟩]
def state61 : List Endpoint := [⟨234, true, (209753/1000000)⟩, ⟨689, true, (295553/1000000)⟩, ⟨146, true, (159607/500000)⟩, ⟨258, true, (99849/200000)⟩, ⟨247, true, (295117/1000000)⟩, ⟨146, false, (523463/1000000)⟩, ⟨235, true, (51007/125000)⟩, ⟨56, true, (298123/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [0], ⟨123, true, (209753/1000000)⟩⟩, ⟨.polynomial 63, [22], ⟨134, false, (433949/500000)⟩⟩, ⟨.polynomial 63, [28], ⟨145, false, (36421/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [31, 40, 16, 57, 28, 44, 30], ⟨478, true, (154591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [37, 43, 52, 8, 3, 2], ⟨137, false, (115333/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [37, 23, 13, 9, 57, 51, 29], ⟨378, true, (37459/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [4, 8, 51, 20, 35, 3], ⟨456, false, (269527/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [2, 17, 51, 52, 53, 30, 3], ⟨468, true, (155301/1000000)⟩⟩]
def state62 : List Endpoint := [⟨468, true, (155301/1000000)⟩, ⟨456, false, (269527/1000000)⟩, ⟨378, true, (37459/200000)⟩, ⟨137, false, (115333/250000)⟩, ⟨478, true, (154591/1000000)⟩, ⟨145, false, (36421/125000)⟩, ⟨134, false, (433949/500000)⟩, ⟨123, true, (209753/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨468, true, (155301/1000000)⟩, ⟨456, false, (269527/1000000)⟩, ⟨378, true, (37459/200000)⟩, ⟨689, true, (295553/1000000)⟩, ⟨258, true, (99849/200000)⟩, ⟨146, false, (523463/1000000)⟩, ⟨56, true, (298123/1000000)⟩, ⟨357, true, (180977/1000000)⟩, ⟨167, true, (117097/1000000)⟩, ⟨467, true, (109117/1000000)⟩, ⟨568, true, (131179/500000)⟩, ⟨678, true, (109553/1000000)⟩, ⟨569, true, (159577/500000)⟩, ⟨259, false, (189/251)⟩, ⟨39, false, (51624391933/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 9, 11, 13, 15, 17, 18, 19, 20, 25, 30, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 55, 57, 58, 59, 61, 62] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 8, 9, 19, 20, 18, 12], ⟨579, true, (133179/1000000)⟩⟩, ⟨.polynomial 65, [18, 12], ⟨58, true, (709403/1000000)⟩⟩, ⟨.polynomial 71, [9, 23, 1], ⟨359, true, (101789/250000)⟩⟩, ⟨.polynomial 74, [5, 24, 18], ⟨389, true, (74659/200000)⟩⟩, ⟨.polynomial 80, [31, 14, 30, 4, 5], ⟨268, true, (9007/62500)⟩⟩, ⟨.polynomial 90, [20, 31, 8, 30, 21, 9, 18], ⟨678, true, (2193/20000)⟩⟩, ⟨.polynomial 83, [12, 2, 34, 3, 4, 28, 20], ⟨568, true, (32817/125000)⟩⟩, ⟨.polynomial 50, [33, 2, 0], ⟨258, true, (7807/15625)⟩⟩]
def state63 : List Endpoint := [⟨258, true, (7807/15625)⟩, ⟨568, true, (32817/125000)⟩, ⟨678, true, (2193/20000)⟩, ⟨268, true, (9007/62500)⟩, ⟨389, true, (74659/200000)⟩, ⟨359, true, (101789/250000)⟩, ⟨58, true, (709403/1000000)⟩, ⟨579, true, (133179/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [2, 24, 23], ⟨689, true, (5913/20000)⟩⟩, ⟨.polynomial 90, [24, 35, 0, 34, 25, 1, 22], ⟨678, true, (109711/1000000)⟩⟩]
def state64 : List Endpoint := [⟨678, true, (109711/1000000)⟩, ⟨689, true, (5913/20000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[11]), ((-21/250),[])]
def factor1 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
namespace CoordinateRelation2
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation2
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), (2,[6, 9]), (-1,[6]), (-1,[4, 9]), (-2,[7, 8]), (1,[4, 7]), (1,[8]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), ((-10137/20000),[])]
namespace CoordinateRelation3
def terms : SignedPoly := [((-279/500),[]), (1,[(3,8,9)]), (1,[(3,9,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation3
def factor3 : Polynomial := [(1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), (1,[5, 12]), (-1,[2, 5]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), (1,[5, 6]), (-1,[5, 8]), ((-279/500),[])]
namespace CoordinateRelation4
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
end CoordinateRelation4
def factor4 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[10]), (1,[]), (-1,[2, 11]), (1,[2, 3])]
namespace CoordinateRelation5
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
end CoordinateRelation5
def factor5 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(1,[5]),(-1,[3])]
def factor7 : Polynomial := [(1,[2]),(-1,[4])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-109711/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[1]), ((-31/251),[])]
def factor20 : Polynomial := [(-1,[3]), ((220/251),[])]
def factor21 : Polynomial := [(1,[0]), ((-31/251),[])]
def factor22 : Polynomial := [(-1,[4]), ((220/251),[])]
def factor23 : Polynomial := [(1,[9]), ((-304287/500000),[])]
def factor24 : Polynomial := [(1,[8]), ((-1023537/2000000),[])]
def factor25 : Polynomial := [(-1,[0]), ((50567/125000),[])]
def factor26 : Polynomial := [(-1,[10]), (1,[])]
def factor27 : Polynomial := [(1,[2]), ((-672937/1000000),[])]
def factor28 : Polynomial := [(1,[5]), ((-627529/1000000),[])]
def factor29 : Polynomial := [(-1,[2]), ((220/251),[])]
def factor30 : Polynomial := [(-1,[11]), ((371787/1000000),[])]
def factor31 : Polynomial := [(-1,[13]), (1,[])]
def factor32 : Polynomial := [(1,[3]), ((-627529/1000000),[])]
def factor33 : Polynomial := [(1,[6]), ((-181903/500000),[])]
def factor34 : Polynomial := [(1,[4]), ((-672937/1000000),[])]
def factor35 : Polynomial := [(-1,[5]), ((220/251),[])]
def factor36 : Polynomial := [(-1,[6]), ((333963/500000),[])]
def factor37 : Polynomial := [(1,[12]), ((-31/251),[])]
def factor38 : Polynomial := [(1,[7]), ((-43301/200000),[])]
def factor39 : Polynomial := [(-1,[9]), ((736731/1000000),[])]
def factor40 : Polynomial := [(1,[10]), ((-211493/250000),[])]
def factor41 : Polynomial := [(-1,[12]), ((414393/1000000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41], [(6,[19, 20]), (14,[21, 22]), (34,[19, 23]), (4,[21, 24]), (11,[25, 26]), (28,[27, 28]), (51,[29, 23]), (28,[27, 30]), (51,[29, 31]), (6,[32, 33]), (17,[20, 24]), (8,[34, 28]), (3,[22, 35]), (25,[22, 23]), (39,[28, 36]), (21,[28, 24]), (39,[35, 37]), (49,[36, 30]), (49,[38, 26]), (2,[36, 31]), (66,[24, 30]), (100,[39, 26]), (2,[24, 31]), (67,[40, 31]), (89,[30, 41]), (34,[0, 24]), (51,[1, 19]), (70,[1, 29]), (2,[1, 37]), (11,[2]), (39,[3]), (11,[4]), (11,[5]), (7,[6]), (10,[7]), (11,[8]), (1,[9]), (4,[10]), (6,[11]), (29,[12]), (57,[13]), (70,[14]), (51,[15]), (17,[16]), (2,[17]), (51,[18])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state64, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_bounds.overlap_rational.2.1
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation2.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation2.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation2.terms) hs (by decide +kernel) hr
    unfold factor2
    norm_num [CoordinateRelation2.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation3.terms (by
      have hSpread := p.quad_spread (i := 2) (j := 3) (k := 6) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 3) (b := 8)
          (c := 9) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 3) (b := 8) (c := 9) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 3) (b := 8) (c := 9) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (8,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (8,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (3,9,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (3,9,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.2.2
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 8) (W 6) (W 7))
      norm_num [CoordinateRelation3.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation3.terms) hs (by decide +kernel) hr
    unfold factor3
    norm_num [CoordinateRelation3.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation4.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [CoordinateRelation4.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation5.terms (by
      have h := p.upper_area.2
      norm_num [CoordinateRelation5.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (109711/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((109711/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (304287/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (1023537/2000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (50567/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (672937/1000000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (627529/1000000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (371787/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (627529/1000000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (181903/500000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (672937/1000000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (333963/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (43301/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (736731/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (211493/250000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (414393/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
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
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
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
  exact weighted_false p hbox hs hstate64


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(1023537/2000000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmpmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmpmmpph
