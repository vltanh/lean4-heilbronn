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

/-! The scalar contradiction of the BC/FS route Rppmmmpmpmmppl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmpmmppl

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

def splitBox : Box := [((31/251),(105311/250000)), ((31/251),(107387/250000)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((344221/1000000),(137531/200000)), ((43301/200000),(134121/250000)), ((84961/250000),(1023537/2000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(12769/31250)), ((31/251),(108457/250000)), ((5197/6250),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-2100358697/12500000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2428240009/62500000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((573627874049/12550000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-83109939/1260020000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1889988441423/15687500000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-36557080687/250000000000))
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
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((26261413132411/502000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-601891428901/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-47454631401/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨389, false, (4718634757723/7843750000000)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨137, false, (237012383913829/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨279, false, (194907787/502000000)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (151349269601061/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (151349269601061/251000000000000)⟩, ⟨39, false, (12943903917/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (185591801281/500000000000)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨24, false, (9675983128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (94346604511/400000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93443858573/1000000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (4718634757723/7843750000000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,7) false (237012383913829/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((237012383913829/502000000000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51602916373/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51602916373/63001000000))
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
    cap_seed hs (2,7,9) true (194907787/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((194907787/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (5507246233/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((5507246233/12600200000))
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
    cap_seed hs (2,5,8) false (51602916373/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51602916373/63001000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (151349269601061/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((151349269601061/251000000000000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,7,9) true (12807119287/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((12807119287/31500500000))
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
    cap_seed hs (0,2,7) true (185591801281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((185591801281/500000000000))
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
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (94346604511/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-94346604511/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (93443858573/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-93443858573/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 9 0 5 6 8
def clause : Clause := [[(-1,[56, 189]), (-1,[568, 19]), (-1,[68, 159]), (1,[58, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 6 2 4 5 9
def clause : Clause := [[(-1,[245, 369]), (-1,[459, 236]), (-1,[259, 346]), (1,[249, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 72, 27], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [54, 43, 37], ⟨349, true, (210933/500000)⟩⟩, ⟨.polynomial 2, [91, 78, 89, 85, 24], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 3, [87, 75, 86, 81, 22], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [80, 77, 79, 78, 21], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [83, 76, 80, 77, 24], ⟨69, true, (230777/1000000)⟩⟩, ⟨.polynomial 6, [95, 71, 92, 76, 31], ⟨123, true, (11873/100000)⟩⟩, ⟨.polynomial 7, [95, 66, 93, 69, 20], ⟨29, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (103239/1000000)⟩, ⟨123, true, (11873/100000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨349, true, (210933/500000)⟩, ⟨69, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [63, 54, 60, 59, 14], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [60, 53, 59, 57, 11], ⟨356, true, (7751/50000)⟩⟩, ⟨.polynomial 10, [94, 45, 5, 59, 14], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 11, [87, 49, 0, 50, 31], ⟨589, true, (61731/500000)⟩⟩, ⟨.polynomial 12, [5, 49, 77, 59, 18], ⟨127, true, (233507/1000000)⟩⟩, ⟨.polynomial 13, [67, 48, 58, 53, 17], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 14, [94, 74, 91, 77, 37], ⟨457, true, (23301/250000)⟩⟩, ⟨.polynomial 15, [83, 52, 78, 62, 24], ⟨347, true, (237459/1000000)⟩⟩]
def state1 : List Endpoint := [⟨347, true, (237459/1000000)⟩, ⟨457, true, (23301/250000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (233507/1000000)⟩, ⟨589, true, (61731/500000)⟩, ⟨59, true, (53249/500000)⟩, ⟨356, true, (7751/50000)⟩, ⟨358, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [84, 42, 73, 58, 24], ⟨378, true, (16707/125000)⟩⟩, ⟨.polynomial 17, [80, 48, 74, 54, 26], ⟨478, true, (118729/1000000)⟩⟩, ⟨.polynomial 18, [15, 59, 89, 85, 25], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 19, [16, 46, 91, 75, 36], ⟨268, true, (53249/500000)⟩⟩, ⟨.polynomial 20, [96, 47, 92, 8, 37], ⟨568, true, (234009/1000000)⟩⟩, ⟨.polynomial 21, [13, 51, 94, 77, 38], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 22, [88, 48, 78, 64, 22], ⟨279, true, (150419/1000000)⟩⟩, ⟨.polynomial 23, [60, 112, 70, 111, 7, 109, 29], ⟨27, true, (3871/31250)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (3871/31250)⟩, ⟨279, true, (150419/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨568, true, (234009/1000000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨478, true, (118729/1000000)⟩, ⟨378, true, (16707/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [89, 68, 61, 93, 87, 72, 33], ⟨346, true, (11341/50000)⟩⟩, ⟨.polynomial 25, [106, 66, 97, 23, 104, 68, 46], ⟨468, true, (27721/250000)⟩⟩, ⟨.polynomial 26, [90, 68, 84, 24, 89, 69, 41], ⟨467, true, (1532/15625)⟩⟩, ⟨.polynomial 27, [99, 65, 54, 109, 21, 66, 44], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 28, [100, 60, 55, 105, 99, 62, 27], ⟨578, true, (196509/1000000)⟩⟩, ⟨.polynomial 29, [107, 59, 8, 102, 101, 64, 48], ⟨169, true, (61753/500000)⟩⟩, ⟨.polynomial 30, [27, 58, 101, 88, 22, 59, 37], ⟨67, true, (11943/125000)⟩⟩, ⟨.polynomial 31, [22, 0, 107, 75, 12, 65, 53], ⟨678, true, (3039/31250)⟩⟩]
def state3 : List Endpoint := [⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩, ⟨169, true, (61753/500000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨467, true, (1532/15625)⟩, ⟨468, true, (27721/250000)⟩, ⟨346, true, (11341/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩, ⟨169, true, (61753/500000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨467, true, (1532/15625)⟩, ⟨468, true, (27721/250000)⟩, ⟨346, true, (11341/50000)⟩, ⟨27, true, (3871/31250)⟩, ⟨279, true, (150419/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨478, true, (118729/1000000)⟩, ⟨378, true, (16707/125000)⟩, ⟨457, true, (23301/250000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (233507/1000000)⟩, ⟨356, true, (7751/50000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨137, false, (237012383913829/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (151349269601061/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (151349269601061/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨24, false, (9675983128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 22, 28, 29, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 60, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 80, 83, 84, 86, 87, 88, 90, 92, 93, 94, 96, 97, 99, 100, 101, 103, 104, 105, 108, 109, 110, 112, 113, 116, 117, 118, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 44, 16, 63, 10, 5, 31], ⟨167, true, (48767/500000)⟩⟩, ⟨.polynomial 33, [62, 0, 54, 57, 61, 49, 25], ⟨467, true, (25121/250000)⟩⟩, ⟨.polynomial 34, [79, 45, 75, 48, 77, 46, 39], ⟨568, true, (762/3125)⟩⟩, ⟨.polynomial 35, [22, 4, 59], ⟨37, true, (291783/1000000)⟩⟩, ⟨.polynomial 36, [82, 80, 19], ⟨45, true, (69801/250000)⟩⟩, ⟨.polynomial 37, [84, 78, 11], ⟨48, true, (74221/250000)⟩⟩, ⟨.polynomial 38, [82, 7, 54], ⟨56, true, (35193/125000)⟩⟩, ⟨.polynomial 39, [83, 45, 10], ⟨78, false, (293493/500000)⟩⟩]
def state4 : List Endpoint := [⟨78, false, (293493/500000)⟩, ⟨56, true, (35193/125000)⟩, ⟨48, true, (74221/250000)⟩, ⟨45, true, (69801/250000)⟩, ⟨37, true, (291783/1000000)⟩, ⟨568, true, (762/3125)⟩, ⟨467, true, (25121/250000)⟩, ⟨167, true, (48767/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [79, 73, 26], ⟨235, true, (17051/50000)⟩⟩, ⟨.polynomial 41, [76, 74, 13], ⟨245, true, (309163/1000000)⟩⟩, ⟨.polynomial 42, [77, 73, 8], ⟨247, true, (71621/250000)⟩⟩, ⟨.polynomial 43, [75, 20, 57], ⟨259, true, (336419/1000000)⟩⟩, ⟨.polynomial 44, [75, 23, 12], ⟨278, true, (148373/500000)⟩⟩, ⟨.polynomial 45, [39, 20, 70], ⟨146, false, (22267/40000)⟩⟩, ⟨.polynomial 46, [71, 70, 13], ⟨137, true, (141767/500000)⟩⟩, ⟨.polynomial 47, [72, 70, 17], ⟨139, true, (154753/500000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (154753/500000)⟩, ⟨137, true, (141767/500000)⟩, ⟨146, false, (22267/40000)⟩, ⟨278, true, (148373/500000)⟩, ⟨259, true, (336419/1000000)⟩, ⟨247, true, (71621/250000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨235, true, (17051/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [30, 70, 59], ⟨389, true, (39957/125000)⟩⟩, ⟨.polynomial 49, [67, 15, 16], ⟨146, true, (145509/500000)⟩⟩, ⟨.polynomial 50, [68, 31, 63], ⟨148, true, (304729/1000000)⟩⟩, ⟨.polynomial 51, [19, 63, 62], ⟨689, true, (17703/62500)⟩⟩, ⟨.polynomial 52, [90, 42], ⟨123, true, (30047/200000)⟩⟩, ⟨.polynomial 53, [9, 62], ⟨59, true, (26649/200000)⟩⟩, ⟨.polynomial 54, [13, 55], ⟨234, true, (140013/1000000)⟩⟩, ⟨.polynomial 55, [83], ⟨145, false, (153/500)⟩⟩]
def state6 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨234, true, (140013/1000000)⟩, ⟨59, true, (26649/200000)⟩, ⟨123, true, (30047/200000)⟩, ⟨689, true, (17703/62500)⟩, ⟨148, true, (304729/1000000)⟩, ⟨146, true, (145509/500000)⟩, ⟨389, true, (39957/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [82], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [67, 92, 104, 106, 66, 64], ⟨56, false, (52243/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [67, 90, 102, 34, 109, 66], ⟨37, false, (29931/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [68, 91, 103, 35, 107, 18], ⟨357, true, (779/5000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 46, 21, 47, 102, 12, 77], ⟨169, true, (32509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 1, 105, 25, 23, 88, 81], ⟨478, true, (129241/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [3, 86, 31, 49, 24, 89, 0], ⟨468, true, (5237/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [5, 79, 32, 107, 25, 83, 0], ⟨478, true, (27209/200000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (27209/200000)⟩, ⟨468, true, (5237/40000)⟩, ⟨478, true, (129241/1000000)⟩, ⟨169, true, (32509/200000)⟩, ⟨357, true, (779/5000)⟩, ⟨37, false, (29931/50000)⟩, ⟨56, false, (52243/100000)⟩, ⟨345, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 29, 105, 25, 112, 44], ⟨36, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [71, 30, 106, 26, 11, 105], ⟨69, true, (237061/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 34, 107, 35, 117, 104, 103], ⟨236, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [71, 15, 1, 108, 73, 13], ⟨56, false, (486109/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [72, 16, 2, 109, 56, 98], ⟨268, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [73, 17, 3, 110, 32, 89, 88], ⟨456, true, (153173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 0, 103, 105, 104, 26], ⟨269, true, (39731/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [71, 89, 56, 28, 16, 99], ⟨347, true, (241691/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, true, (241691/1000000)⟩, ⟨269, true, (39731/250000)⟩, ⟨456, true, (153173/1000000)⟩, ⟨268, true, (106999/1000000)⟩, ⟨56, false, (486109/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨69, true, (237061/1000000)⟩, ⟨36, true, (21569/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨347, true, (241691/1000000)⟩, ⟨269, true, (39731/250000)⟩, ⟨268, true, (106999/1000000)⟩, ⟨56, false, (486109/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨69, true, (237061/1000000)⟩, ⟨36, true, (21569/200000)⟩, ⟨478, true, (27209/200000)⟩, ⟨169, true, (32509/200000)⟩, ⟨357, true, (779/5000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨59, true, (26649/200000)⟩, ⟨123, true, (30047/200000)⟩, ⟨689, true, (17703/62500)⟩, ⟨148, true, (304729/1000000)⟩, ⟨146, true, (145509/500000)⟩, ⟨389, true, (39957/125000)⟩, ⟨137, true, (141767/500000)⟩, ⟨146, false, (22267/40000)⟩, ⟨278, true, (148373/500000)⟩, ⟨247, true, (71621/250000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨56, true, (35193/125000)⟩, ⟨568, true, (762/3125)⟩, ⟨467, true, (25121/250000)⟩, ⟨167, true, (48767/500000)⟩, ⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩, ⟨346, true, (11341/50000)⟩, ⟨279, true, (150419/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (233507/1000000)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨137, false, (237012383913829/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 33, 37, 38, 39, 40, 41, 47, 49, 56, 57, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 103, 104, 105, 106, 107, 108, 109, 113, 114, 116, 118, 119, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [44, 58, 32, 21, 71, 31], ⟨479, true, (55277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [44, 0, 31, 22, 75, 68, 18], ⟨378, true, (167083/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 16, 3, 4, 24, 62, 61], ⟨456, true, (32571/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [42, 55, 33, 23, 25, 63, 62], ⟨457, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [42, 20, 69, 33, 14, 15], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [43, 21, 70, 34, 41, 16], ⟨156, false, (589143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [44, 64, 24, 6, 19, 79], ⟨127, true, (6011/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [45, 65, 25, 7, 17, 18], ⟨457, false, (103507/500000)⟩⟩]
def state9 : List Endpoint := [⟨457, false, (103507/500000)⟩, ⟨127, true, (6011/25000)⟩, ⟨156, false, (589143/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨457, true, (23187/200000)⟩, ⟨456, true, (32571/200000)⟩, ⟨378, true, (167083/1000000)⟩, ⟨479, true, (55277/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 66, 26, 8, 74, 69], ⟨157, true, (113589/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [43, 35, 73, 74, 75, 18], ⟨356, true, (167391/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [44, 36, 74, 75, 77, 25, 17], ⟨468, true, (8949/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [30, 37, 36, 69, 70, 68, 66], ⟨579, true, (124073/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [6, 38, 68, 3, 72, 27, 1], ⟨478, true, (68049/500000)⟩⟩, ⟨.polynomial 57, [69, 40], ⟨58, true, (348549/500000)⟩⟩, ⟨.polynomial 58, [42, 67], ⟨89, true, (347697/500000)⟩⟩, ⟨.polynomial 59, [83, 41], ⟨124, true, (87173/125000)⟩⟩]
def state10 : List Endpoint := [⟨124, true, (87173/125000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨478, true, (68049/500000)⟩, ⟨579, true, (124073/1000000)⟩, ⟨468, true, (8949/62500)⟩, ⟨356, true, (167391/1000000)⟩, ⟨157, true, (113589/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 60, [80, 41], ⟨134, true, (350167/500000)⟩⟩, ⟨.polynomial 61, [23, 22, 80], ⟨39, true, (218953/500000)⟩⟩, ⟨.polynomial 62, [97, 93, 7], ⟨48, true, (10287/31250)⟩⟩, ⟨.polynomial 63, [23, 87, 83], ⟨237, true, (308469/1000000)⟩⟩, ⟨.polynomial 64, [24, 21, 83], ⟨239, true, (374393/1000000)⟩⟩, ⟨.polynomial 65, [93, 91, 18], ⟨245, true, (69771/200000)⟩⟩, ⟨.polynomial 66, [91, 15, 13], ⟨125, true, (447029/1000000)⟩⟩, ⟨.polynomial 67, [93, 25, 47], ⟨258, true, (443839/1000000)⟩⟩]
def state11 : List Endpoint := [⟨258, true, (443839/1000000)⟩, ⟨125, true, (447029/1000000)⟩, ⟨245, true, (69771/200000)⟩, ⟨239, true, (374393/1000000)⟩, ⟨237, true, (308469/1000000)⟩, ⟨48, true, (10287/31250)⟩, ⟨39, true, (218953/500000)⟩, ⟨134, true, (350167/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [24, 86, 23], ⟨349, true, (89049/200000)⟩⟩, ⟨.polynomial 68, [34, 87, 13], ⟨359, true, (372873/1000000)⟩⟩, ⟨.polynomial 69, [91, 89, 34], ⟨139, true, (69709/200000)⟩⟩, ⟨.polynomial 70, [25, 89, 79], ⟨389, true, (353083/1000000)⟩⟩, ⟨.polynomial 71, [86, 15, 82], ⟨148, true, (161049/500000)⟩⟩, ⟨.polynomial 72, [54, 28, 82], ⟨469, true, (152019/500000)⟩⟩, ⟨.polynomial 73, [86, 18, 83], ⟨569, true, (310073/1000000)⟩⟩, ⟨.polynomial 5, [54, 16, 43, 106, 80], ⟨69, true, (237509/1000000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (237509/1000000)⟩, ⟨569, true, (310073/1000000)⟩, ⟨469, true, (152019/500000)⟩, ⟨148, true, (161049/500000)⟩, ⟨389, true, (353083/1000000)⟩, ⟨139, true, (69709/200000)⟩, ⟨359, true, (372873/1000000)⟩, ⟨349, true, (89049/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨69, true, (237509/1000000)⟩, ⟨569, true, (310073/1000000)⟩, ⟨469, true, (152019/500000)⟩, ⟨148, true, (161049/500000)⟩, ⟨389, true, (353083/1000000)⟩, ⟨139, true, (69709/200000)⟩, ⟨359, true, (372873/1000000)⟩, ⟨349, true, (89049/200000)⟩, ⟨258, true, (443839/1000000)⟩, ⟨125, true, (447029/1000000)⟩, ⟨245, true, (69771/200000)⟩, ⟨239, true, (374393/1000000)⟩, ⟨237, true, (308469/1000000)⟩, ⟨48, true, (10287/31250)⟩, ⟨39, true, (218953/500000)⟩, ⟨134, true, (350167/500000)⟩, ⟨124, true, (87173/125000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨579, true, (124073/1000000)⟩, ⟨468, true, (8949/62500)⟩, ⟨356, true, (167391/1000000)⟩, ⟨457, false, (103507/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨457, true, (23187/200000)⟩, ⟨56, false, (486109/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨689, true, (17703/62500)⟩, ⟨137, true, (141767/500000)⟩, ⟨146, false, (22267/40000)⟩, ⟨247, true, (71621/250000)⟩, ⟨56, true, (35193/125000)⟩, ⟨568, true, (762/3125)⟩, ⟨346, true, (11341/50000)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨137, false, (237012383913829/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 35, 42, 46, 50, 51, 53, 55, 56, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 13, [15, 57, 5, 61, 37], ⟨149, true, (123421/1000000)⟩⟩, ⟨.polynomial 74, [79, 71, 32, 73, 24], ⟨26, true, (127343/1000000)⟩⟩, ⟨.polynomial 75, [74, 23, 72, 35, 25], ⟨236, true, (134029/1000000)⟩⟩, ⟨.polynomial 76, [75, 35, 73, 23, 26], ⟨268, true, (65793/500000)⟩⟩, ⟨.polynomial 77, [76, 5, 74, 6, 27], ⟨269, true, (41759/200000)⟩⟩, ⟨.polynomial 14, [82, 74, 81, 35, 27], ⟨27, true, (170481/1000000)⟩⟩, ⟨.polynomial 15, [18, 64, 36, 34, 47], ⟨347, true, (251479/1000000)⟩⟩, ⟨.polynomial 78, [80, 7, 11, 5, 18, 81, 47], ⟨36, true, (116223/1000000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (116223/1000000)⟩, ⟨347, true, (251479/1000000)⟩, ⟨27, true, (170481/1000000)⟩, ⟨269, true, (41759/200000)⟩, ⟨268, true, (65793/500000)⟩, ⟨236, true, (134029/1000000)⟩, ⟨26, true, (127343/1000000)⟩, ⟨149, true, (123421/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [73, 77, 72, 17, 36, 78, 55], ⟨167, true, (25429/250000)⟩⟩, ⟨.polynomial 80, [62, 79, 36, 78, 63, 17, 51], ⟨678, true, (101287/1000000)⟩⟩, ⟨.polynomial 24, [26, 74, 68, 7, 40, 75, 51], ⟨346, true, (237863/1000000)⟩⟩, ⟨.polynomial 81, [42, 73, 67, 25, 87, 74, 47], ⟨67, true, (12543/125000)⟩⟩, ⟨.polynomial 82, [22, 75, 82, 19, 84, 18, 35], ⟨239, true, (79353/200000)⟩⟩, ⟨.polynomial 83, [29, 75, 71, 0, 43, 18, 51], ⟨127, true, (246139/1000000)⟩⟩, ⟨.polynomial 83, [30, 76, 72, 1, 44, 19, 55], ⟨349, true, (230633/500000)⟩⟩, ⟨.polynomial 26, [87, 77, 83, 0, 45, 78, 61], ⟨467, true, (103839/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (103839/1000000)⟩, ⟨349, true, (230633/500000)⟩, ⟨127, true, (246139/1000000)⟩, ⟨239, true, (79353/200000)⟩, ⟨67, true, (12543/125000)⟩, ⟨346, true, (237863/1000000)⟩, ⟨678, true, (101287/1000000)⟩, ⟨167, true, (25429/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [37, 74, 72, 31, 80, 77, 45], ⟨357, true, (82799/500000)⟩⟩, ⟨.polynomial 85, [74, 10, 22, 41, 23, 75, 54], ⟨479, true, (112349/1000000)⟩⟩, ⟨.polynomial 34, [49, 71, 92, 37, 36, 72, 67], ⟨568, true, (126119/500000)⟩⟩, ⟨.polynomial 86, [29, 73, 89, 1, 91, 38, 42], ⟨279, true, (198991/1000000)⟩⟩, ⟨.polynomial 87, [14, 96, 89], ⟨25, true, (356481/1000000)⟩⟩, ⟨.polynomial 35, [13, 9, 85], ⟨37, true, (309567/1000000)⟩⟩, ⟨.polynomial 38, [98, 10, 78], ⟨56, true, (35793/125000)⟩⟩, ⟨.polynomial 88, [20, 18, 86], ⟨239, true, (27239/62500)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (27239/62500)⟩, ⟨56, true, (35793/125000)⟩, ⟨37, true, (309567/1000000)⟩, ⟨25, true, (356481/1000000)⟩, ⟨279, true, (198991/1000000)⟩, ⟨568, true, (126119/500000)⟩, ⟨479, true, (112349/1000000)⟩, ⟨357, true, (82799/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 42, [96, 92, 8], ⟨247, true, (289839/1000000)⟩⟩, ⟨.polynomial 89, [95, 21, 6], ⟨258, true, (59603/125000)⟩⟩, ⟨.polynomial 43, [95, 6, 45], ⟨259, true, (6501/15625)⟩⟩, ⟨.polynomial 45, [66, 16, 92], ⟨146, false, (17051/31250)⟩⟩, ⟨.polynomial 46, [93, 92, 19], ⟨137, true, (71929/250000)⟩⟩, ⟨.polynomial 49, [87, 13, 20], ⟨146, true, (59711/200000)⟩⟩, ⟨.polynomial 51, [20, 84, 83], ⟨689, true, (287287/1000000)⟩⟩, ⟨.polynomial 90, [7, 65], ⟨123, true, (173373/1000000)⟩⟩]
def state16 : List Endpoint := [⟨123, true, (173373/1000000)⟩, ⟨689, true, (287287/1000000)⟩, ⟨146, true, (59711/200000)⟩, ⟨137, true, (71929/250000)⟩, ⟨146, false, (17051/31250)⟩, ⟨259, true, (6501/15625)⟩, ⟨258, true, (59603/125000)⟩, ⟨247, true, (289839/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [5, 84], ⟨59, true, (16479/100000)⟩⟩, ⟨.polynomial 55, [48], ⟨145, false, (149833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 55, 11, 26, 109, 39, 91], ⟨169, true, (44121/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 18, 111, 13, 110, 40, 92], ⟨179, true, (60057/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [61, 92, 24, 112, 49, 96, 56], ⟨478, true, (73893/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [87, 18, 111, 14, 4, 54], ⟨69, true, (30583/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [86, 7, 0, 112, 88, 5], ⟨56, false, (478723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [84, 97, 25, 14, 110, 38], ⟨479, true, (114449/1000000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (114449/1000000)⟩, ⟨56, false, (478723/1000000)⟩, ⟨69, true, (30583/125000)⟩, ⟨478, true, (73893/500000)⟩, ⟨179, true, (60057/500000)⟩, ⟨169, true, (44121/250000)⟩, ⟨145, false, (149833/500000)⟩, ⟨59, true, (16479/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨479, true, (114449/1000000)⟩, ⟨56, false, (478723/1000000)⟩, ⟨69, true, (30583/125000)⟩, ⟨478, true, (73893/500000)⟩, ⟨179, true, (60057/500000)⟩, ⟨169, true, (44121/250000)⟩, ⟨145, false, (149833/500000)⟩, ⟨59, true, (16479/100000)⟩, ⟨123, true, (173373/1000000)⟩, ⟨689, true, (287287/1000000)⟩, ⟨146, true, (59711/200000)⟩, ⟨137, true, (71929/250000)⟩, ⟨146, false, (17051/31250)⟩, ⟨258, true, (59603/125000)⟩, ⟨247, true, (289839/1000000)⟩, ⟨239, true, (27239/62500)⟩, ⟨56, true, (35793/125000)⟩, ⟨25, true, (356481/1000000)⟩, ⟨279, true, (198991/1000000)⟩, ⟨568, true, (126119/500000)⟩, ⟨357, true, (82799/500000)⟩, ⟨467, true, (103839/1000000)⟩, ⟨67, true, (12543/125000)⟩, ⟨346, true, (237863/1000000)⟩, ⟨678, true, (101287/1000000)⟩, ⟨167, true, (25429/250000)⟩, ⟨36, true, (116223/1000000)⟩, ⟨347, true, (251479/1000000)⟩, ⟨269, true, (41759/200000)⟩, ⟨268, true, (65793/500000)⟩, ⟨149, true, (123421/1000000)⟩, ⟨569, true, (310073/1000000)⟩, ⟨148, true, (161049/500000)⟩, ⟨389, true, (353083/1000000)⟩, ⟨245, true, (69771/200000)⟩, ⟨124, true, (87173/125000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨137, false, (237012383913829/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 39, 41, 43, 44, 50, 56, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [47, 0, 18, 14, 76, 70, 33], ⟨378, true, (44751/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [44, 10, 29, 30, 35, 64, 63], ⟨456, true, (176861/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [44, 12, 70, 25, 38, 8], ⟨456, false, (135907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 64, 14, 30, 11, 38], ⟨127, true, (247317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 65, 15, 31, 73, 68], ⟨157, true, (57089/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 0, 16, 25, 87, 22, 86], ⟨27, true, (179489/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [44, 31, 73, 74, 75, 26], ⟨356, true, (169321/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [45, 32, 74, 75, 77, 39, 10], ⟨468, true, (74459/500000)⟩⟩]
def state18 : List Endpoint := [⟨468, true, (74459/500000)⟩, ⟨356, true, (169321/1000000)⟩, ⟨27, true, (179489/1000000)⟩, ⟨157, true, (57089/500000)⟩, ⟨127, true, (247317/1000000)⟩, ⟨456, false, (135907/500000)⟩, ⟨456, true, (176861/1000000)⟩, ⟨378, true, (44751/250000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [20, 33, 29, 69, 70, 68, 39], ⟨579, true, (64999/500000)⟩⟩, ⟨.polynomial 57, [68, 33], ⟨58, true, (701137/1000000)⟩⟩, ⟨.polynomial 58, [32, 67], ⟨89, true, (350097/500000)⟩⟩, ⟨.polynomial 59, [82, 36], ⟨124, true, (350783/500000)⟩⟩, ⟨.polynomial 60, [79, 33], ⟨134, true, (703689/1000000)⟩⟩, ⟨.polynomial 91, [7, 92, 85], ⟨25, true, (365489/1000000)⟩⟩, ⟨.polynomial 61, [40, 16, 80], ⟨39, true, (453887/1000000)⟩⟩, ⟨.polynomial 62, [95, 92, 7], ⟨48, true, (167459/500000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (167459/500000)⟩, ⟨39, true, (453887/1000000)⟩, ⟨25, true, (365489/1000000)⟩, ⟨134, true, (703689/1000000)⟩, ⟨124, true, (350783/500000)⟩, ⟨89, true, (350097/500000)⟩, ⟨58, true, (701137/1000000)⟩, ⟨579, true, (64999/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 65, [91, 89, 14], ⟨245, true, (362861/1000000)⟩⟩, ⟨.polynomial 66, [89, 13, 12], ⟨125, true, (90899/200000)⟩⟩, ⟨.polynomial 92, [90, 36, 9], ⟨259, true, (421989/1000000)⟩⟩, ⟨.polynomial 69, [87, 85, 24], ⟨139, true, (90621/250000)⟩⟩, ⟨.polynomial 70, [19, 85, 76], ⟨389, true, (91251/250000)⟩⟩, ⟨.polynomial 71, [82, 24, 79], ⟨148, true, (166893/500000)⟩⟩, ⟨.polynomial 72, [43, 22, 79], ⟨469, true, (38911/125000)⟩⟩, ⟨.polynomial 73, [82, 14, 80], ⟨569, true, (157999/500000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (157999/500000)⟩, ⟨469, true, (38911/125000)⟩, ⟨148, true, (166893/500000)⟩, ⟨389, true, (91251/250000)⟩, ⟨139, true, (90621/250000)⟩, ⟨259, true, (421989/1000000)⟩, ⟨125, true, (90899/200000)⟩, ⟨245, true, (362861/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 5, [40, 13, 31, 101, 77], ⟨69, true, (246233/1000000)⟩⟩, ⟨.polynomial 93, [8, 55, 13, 87, 72], ⟨145, true, (62767/500000)⟩⟩, ⟨.polynomial 13, [13, 86, 6, 0, 66], ⟨149, true, (6329/50000)⟩⟩, ⟨.polynomial 74, [107, 100, 43, 102, 24], ⟨26, true, (12979/100000)⟩⟩, ⟨.polynomial 75, [103, 21, 101, 51, 25], ⟨236, true, (34829/250000)⟩⟩, ⟨.polynomial 76, [104, 48, 102, 21, 26], ⟨268, true, (137253/1000000)⟩⟩, ⟨.polynomial 77, [105, 6, 103, 7, 27], ⟨269, true, (214623/1000000)⟩⟩, ⟨.polynomial 94, [45, 35, 49, 92, 75], ⟨479, true, (15249/125000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (15249/125000)⟩, ⟨269, true, (214623/1000000)⟩, ⟨268, true, (137253/1000000)⟩, ⟨236, true, (34829/250000)⟩, ⟨26, true, (12979/100000)⟩, ⟨149, true, (6329/50000)⟩, ⟨145, true, (62767/500000)⟩, ⟨69, true, (246233/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨479, true, (15249/125000)⟩, ⟨269, true, (214623/1000000)⟩, ⟨268, true, (137253/1000000)⟩, ⟨236, true, (34829/250000)⟩, ⟨26, true, (12979/100000)⟩, ⟨149, true, (6329/50000)⟩, ⟨145, true, (62767/500000)⟩, ⟨69, true, (246233/1000000)⟩, ⟨569, true, (157999/500000)⟩, ⟨148, true, (166893/500000)⟩, ⟨389, true, (91251/250000)⟩, ⟨139, true, (90621/250000)⟩, ⟨259, true, (421989/1000000)⟩, ⟨125, true, (90899/200000)⟩, ⟨245, true, (362861/1000000)⟩, ⟨48, true, (167459/500000)⟩, ⟨39, true, (453887/1000000)⟩, ⟨25, true, (365489/1000000)⟩, ⟨134, true, (703689/1000000)⟩, ⟨124, true, (350783/500000)⟩, ⟨89, true, (350097/500000)⟩, ⟨58, true, (701137/1000000)⟩, ⟨579, true, (64999/500000)⟩, ⟨468, true, (74459/500000)⟩, ⟨356, true, (169321/1000000)⟩, ⟨456, false, (135907/500000)⟩, ⟨56, false, (478723/1000000)⟩, ⟨179, true, (60057/500000)⟩, ⟨689, true, (287287/1000000)⟩, ⟨137, true, (71929/250000)⟩, ⟨146, false, (17051/31250)⟩, ⟨258, true, (59603/125000)⟩, ⟨247, true, (289839/1000000)⟩, ⟨239, true, (27239/62500)⟩, ⟨56, true, (35793/125000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 33, 36, 41, 43, 44, 45, 46, 47, 48, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 78, [72, 7, 10, 4, 33, 73, 40], ⟨36, true, (63209/500000)⟩⟩, ⟨.polynomial 95, [74, 13, 29, 18, 21, 70, 44], ⟨69, true, (255607/1000000)⟩⟩, ⟨.polynomial 79, [66, 70, 65, 15, 31, 71, 49], ⟨167, true, (20631/200000)⟩⟩, ⟨.polynomial 80, [56, 72, 31, 71, 57, 34, 45], ⟨678, true, (5293/50000)⟩⟩, ⟨.polynomial 24, [23, 67, 62, 7, 36, 68, 45], ⟨346, true, (15037/62500)⟩⟩, ⟨.polynomial 81, [39, 66, 61, 21, 80, 67, 42], ⟨67, true, (10291/100000)⟩⟩, ⟨.polynomial 83, [25, 67, 64, 39, 38, 17, 45], ⟨127, true, (257409/1000000)⟩⟩, ⟨.polynomial 83, [26, 68, 65, 40, 39, 18, 48], ⟨349, true, (96477/200000)⟩⟩]
def state22 : List Endpoint := [⟨349, true, (96477/200000)⟩, ⟨127, true, (257409/1000000)⟩, ⟨67, true, (10291/100000)⟩, ⟨346, true, (15037/62500)⟩, ⟨678, true, (5293/50000)⟩, ⟨167, true, (20631/200000)⟩, ⟨69, true, (255607/1000000)⟩, ⟨36, true, (63209/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 26, [79, 69, 75, 0, 40, 70, 54], ⟨467, true, (53431/500000)⟩⟩, ⟨.polynomial 84, [33, 67, 65, 27, 72, 15, 39], ⟨357, true, (42549/250000)⟩⟩, ⟨.polynomial 96, [24, 37, 69, 3, 22, 68, 54], ⟨157, true, (121813/1000000)⟩⟩, ⟨.polynomial 34, [45, 64, 84, 33, 32, 65, 60], ⟨568, true, (3994/15625)⟩⟩, ⟨.polynomial 86, [26, 66, 81, 12, 83, 34, 37], ⟨279, true, (3287/15625)⟩⟩, ⟨.polynomial 35, [12, 7, 76], ⟨37, true, (40291/125000)⟩⟩, ⟨.polynomial 97, [13, 12, 76], ⟨39, true, (19001/40000)⟩⟩, ⟨.polynomial 38, [90, 9, 71], ⟨56, true, (28891/100000)⟩⟩]
def state23 : List Endpoint := [⟨56, true, (28891/100000)⟩, ⟨39, true, (19001/40000)⟩, ⟨37, true, (40291/125000)⟩, ⟨279, true, (3287/15625)⟩, ⟨568, true, (3994/15625)⟩, ⟨157, true, (121813/1000000)⟩, ⟨357, true, (42549/250000)⟩, ⟨467, true, (53431/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 88, [19, 17, 78], ⟨239, true, (446939/1000000)⟩⟩, ⟨.polynomial 42, [88, 84, 8], ⟨247, true, (146431/500000)⟩⟩, ⟨.polynomial 98, [86, 11, 7], ⟨125, true, (236111/500000)⟩⟩, ⟨.polynomial 89, [88, 21, 7], ⟨258, true, (485869/1000000)⟩⟩, ⟨.polynomial 43, [88, 7, 42], ⟨259, true, (216683/500000)⟩⟩, ⟨.polynomial 46, [85, 84, 18], ⟨137, true, (57831/200000)⟩⟩, ⟨.polynomial 49, [80, 13, 19], ⟨146, true, (303017/1000000)⟩⟩, ⟨.polynomial 99, [14, 23, 77], ⟨469, true, (160927/500000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (160927/500000)⟩, ⟨146, true, (303017/1000000)⟩, ⟨137, true, (57831/200000)⟩, ⟨259, true, (216683/500000)⟩, ⟨258, true, (485869/1000000)⟩, ⟨125, true, (236111/500000)⟩, ⟨247, true, (146431/500000)⟩, ⟨239, true, (446939/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 51, [20, 78, 77], ⟨689, true, (14593/50000)⟩⟩, ⟨.polynomial 90, [8, 61], ⟨123, true, (35559/200000)⟩⟩, ⟨.polynomial 53, [5, 78], ⟨59, true, (85821/500000)⟩⟩, ⟨.polynomial 55, [33], ⟨134, false, (437233/500000)⟩⟩, ⟨.polynomial 55, [46], ⟨145, false, (296311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [80, 53, 13, 28, 103, 40, 86], ⟨169, true, (181827/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 20, 105, 16, 104, 41, 87], ⟨179, true, (121593/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [57, 87, 25, 106, 46, 91, 54], ⟨478, true, (150859/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (150859/1000000)⟩, ⟨179, true, (121593/1000000)⟩, ⟨169, true, (181827/1000000)⟩, ⟨145, false, (296311/1000000)⟩, ⟨134, false, (437233/500000)⟩, ⟨59, true, (85821/500000)⟩, ⟨123, true, (35559/200000)⟩, ⟨689, true, (14593/50000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [80, 7, 30, 105, 82, 5], ⟨56, false, (473423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [78, 91, 26, 15, 7, 5], ⟨137, false, (58829/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 34, 21, 16, 106, 100, 44], ⟨378, true, (45971/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 10, 36, 37, 49, 95, 94], ⟨456, true, (182859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 13, 100, 31, 71, 7], ⟨456, false, (270791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [9, 14, 101, 32, 9], ⟨146, false, (270437/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [76, 27, 16, 28, 116, 55, 115], ⟨27, true, (91447/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 36, 102, 103, 104, 29], ⟨356, true, (17077/100000)⟩⟩]
def state26 : List Endpoint := [⟨356, true, (17077/100000)⟩, ⟨27, true, (91447/500000)⟩, ⟨146, false, (270437/500000)⟩, ⟨456, false, (270791/1000000)⟩, ⟨456, true, (182859/1000000)⟩, ⟨378, true, (45971/250000)⟩, ⟨137, false, (58829/125000)⟩, ⟨56, false, (473423/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨356, true, (17077/100000)⟩, ⟨27, true, (91447/500000)⟩, ⟨146, false, (270437/500000)⟩, ⟨456, false, (270791/1000000)⟩, ⟨456, true, (182859/1000000)⟩, ⟨378, true, (45971/250000)⟩, ⟨137, false, (58829/125000)⟩, ⟨56, false, (473423/1000000)⟩, ⟨478, true, (150859/1000000)⟩, ⟨179, true, (121593/1000000)⟩, ⟨169, true, (181827/1000000)⟩, ⟨689, true, (14593/50000)⟩, ⟨469, true, (160927/500000)⟩, ⟨137, true, (57831/200000)⟩, ⟨258, true, (485869/1000000)⟩, ⟨125, true, (236111/500000)⟩, ⟨247, true, (146431/500000)⟩, ⟨239, true, (446939/1000000)⟩, ⟨56, true, (28891/100000)⟩, ⟨39, true, (19001/40000)⟩, ⟨279, true, (3287/15625)⟩, ⟨568, true, (3994/15625)⟩, ⟨467, true, (53431/500000)⟩, ⟨67, true, (10291/100000)⟩, ⟨346, true, (15037/62500)⟩, ⟨678, true, (5293/50000)⟩, ⟨167, true, (20631/200000)⟩, ⟨69, true, (255607/1000000)⟩, ⟨149, true, (6329/50000)⟩, ⟨569, true, (157999/500000)⟩, ⟨148, true, (166893/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 18, 20, 21, 22, 23, 24, 25, 27, 28, 31, 34, 35, 36, 37, 38, 45, 48, 49, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 26, 59, 60, 61, 30, 8], ⟨468, true, (76007/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 27, 23, 55, 56, 54, 30], ⟨579, true, (131343/1000000)⟩⟩, ⟨.polynomial 57, [54, 27], ⟨58, true, (70571/100000)⟩⟩, ⟨.polynomial 58, [26, 53], ⟨89, true, (17569/25000)⟩⟩, ⟨.polynomial 59, [66, 30], ⟨124, true, (140601/200000)⟩⟩, ⟨.polynomial 60, [64, 27], ⟨134, true, (88339/125000)⟩⟩, ⟨.polynomial 91, [7, 76, 69], ⟨25, true, (184447/500000)⟩⟩, ⟨.polynomial 62, [78, 75, 6], ⟨48, true, (169007/500000)⟩⟩]
def state27 : List Endpoint := [⟨48, true, (169007/500000)⟩, ⟨25, true, (184447/500000)⟩, ⟨134, true, (88339/125000)⟩, ⟨124, true, (140601/200000)⟩, ⟨89, true, (17569/25000)⟩, ⟨58, true, (70571/100000)⟩, ⟨579, true, (131343/1000000)⟩, ⟨468, true, (76007/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 65, [74, 72, 12], ⟨245, true, (368859/1000000)⟩⟩, ⟨.polynomial 92, [72, 29, 7], ⟨259, true, (434711/1000000)⟩⟩, ⟨.polynomial 69, [70, 68, 20], ⟨139, true, (367827/1000000)⟩⟩, ⟨.polynomial 70, [16, 68, 60], ⟨389, true, (92471/250000)⟩⟩, ⟨.polynomial 71, [66, 20, 63], ⟨148, true, (336859/1000000)⟩⟩, ⟨.polynomial 73, [65, 11, 63], ⟨569, true, (317343/1000000)⟩⟩, ⟨.polynomial 93, [5, 42, 9, 69, 54], ⟨145, true, (127861/1000000)⟩⟩, ⟨.polynomial 13, [9, 68, 4, 0, 49], ⟨149, true, (128643/1000000)⟩⟩]
def state28 : List Endpoint := [⟨149, true, (128643/1000000)⟩, ⟨145, true, (127861/1000000)⟩, ⟨569, true, (317343/1000000)⟩, ⟨148, true, (336859/1000000)⟩, ⟨389, true, (92471/250000)⟩, ⟨139, true, (367827/1000000)⟩, ⟨259, true, (434711/1000000)⟩, ⟨245, true, (368859/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [87, 80, 34, 82, 19], ⟨26, true, (65581/500000)⟩⟩, ⟨.polynomial 75, [83, 17, 81, 41, 20], ⟨236, true, (141277/1000000)⟩⟩, ⟨.polynomial 76, [84, 39, 82, 17, 21], ⟨268, true, (27999/200000)⟩⟩, ⟨.polynomial 77, [85, 5, 83, 31, 22], ⟨269, true, (54881/250000)⟩⟩, ⟨.polynomial 94, [36, 29, 40, 74, 57], ⟨479, true, (63117/500000)⟩⟩, ⟨.polynomial 78, [88, 48, 9, 4, 38, 89, 57], ⟨36, true, (64947/500000)⟩⟩, ⟨.polynomial 95, [90, 12, 33, 15, 18, 86, 61], ⟨69, true, (260597/1000000)⟩⟩, ⟨.polynomial 79, [83, 86, 82, 38, 36, 87, 66], ⟨167, true, (52761/500000)⟩⟩]
def state29 : List Endpoint := [⟨167, true, (52761/500000)⟩, ⟨69, true, (260597/1000000)⟩, ⟨36, true, (64947/500000)⟩, ⟨479, true, (63117/500000)⟩, ⟨269, true, (54881/250000)⟩, ⟨268, true, (27999/200000)⟩, ⟨236, true, (141277/1000000)⟩, ⟨26, true, (65581/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 80, [73, 88, 35, 87, 74, 38, 62], ⟨678, true, (107541/1000000)⟩⟩, ⟨.polynomial 100, [16, 83, 80, 7, 15, 49, 65], ⟨356, true, (173453/1000000)⟩⟩, ⟨.polynomial 24, [21, 85, 80, 8, 42, 86, 63], ⟨346, true, (120979/500000)⟩⟩, ⟨.polynomial 81, [45, 84, 79, 46, 97, 85, 60], ⟨67, true, (52919/500000)⟩⟩, ⟨.polynomial 83, [23, 85, 82, 45, 44, 17, 63], ⟨127, true, (262083/1000000)⟩⟩, ⟨.polynomial 83, [24, 86, 83, 46, 45, 18, 66], ⟨349, true, (61393/125000)⟩⟩, ⟨.polynomial 26, [96, 87, 92, 0, 46, 88, 72], ⟨467, true, (108317/1000000)⟩⟩, ⟨.polynomial 84, [5, 85, 83, 25, 90, 16, 33], ⟨357, true, (173323/1000000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (173323/1000000)⟩, ⟨467, true, (108317/1000000)⟩, ⟨349, true, (61393/125000)⟩, ⟨127, true, (262083/1000000)⟩, ⟨67, true, (52919/500000)⟩, ⟨346, true, (120979/500000)⟩, ⟨356, true, (173453/1000000)⟩, ⟨678, true, (107541/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 96, [23, 41, 87, 3, 22, 86, 72], ⟨157, true, (125103/1000000)⟩⟩, ⟨.polynomial 34, [51, 82, 101, 31, 30, 83, 78], ⟨568, true, (64389/250000)⟩⟩, ⟨.polynomial 86, [25, 84, 98, 13, 100, 32, 37], ⟨279, true, (107571/500000)⟩⟩, ⟨.polynomial 35, [13, 7, 94], ⟨37, true, (82183/250000)⟩⟩, ⟨.polynomial 97, [14, 13, 94], ⟨39, true, (483491/1000000)⟩⟩, ⟨.polynomial 38, [107, 9, 89], ⟨56, true, (145919/500000)⟩⟩, ⟨.polynomial 88, [20, 18, 96], ⟨239, true, (453801/1000000)⟩⟩, ⟨.polynomial 42, [105, 101, 8], ⟨247, true, (294317/1000000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (294317/1000000)⟩, ⟨239, true, (453801/1000000)⟩, ⟨56, true, (145919/500000)⟩, ⟨39, true, (483491/1000000)⟩, ⟨37, true, (82183/250000)⟩, ⟨279, true, (107571/500000)⟩, ⟨568, true, (64389/250000)⟩, ⟨157, true, (125103/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨247, true, (294317/1000000)⟩, ⟨239, true, (453801/1000000)⟩, ⟨56, true, (145919/500000)⟩, ⟨39, true, (483491/1000000)⟩, ⟨37, true, (82183/250000)⟩, ⟨279, true, (107571/500000)⟩, ⟨568, true, (64389/250000)⟩, ⟨157, true, (125103/1000000)⟩, ⟨357, true, (173323/1000000)⟩, ⟨467, true, (108317/1000000)⟩, ⟨127, true, (262083/1000000)⟩, ⟨67, true, (52919/500000)⟩, ⟨346, true, (120979/500000)⟩, ⟨356, true, (173453/1000000)⟩, ⟨678, true, (107541/1000000)⟩, ⟨167, true, (52761/500000)⟩, ⟨69, true, (260597/1000000)⟩, ⟨36, true, (64947/500000)⟩, ⟨479, true, (63117/500000)⟩, ⟨269, true, (54881/250000)⟩, ⟨268, true, (27999/200000)⟩, ⟨149, true, (128643/1000000)⟩, ⟨145, true, (127861/1000000)⟩, ⟨569, true, (317343/1000000)⟩, ⟨148, true, (336859/1000000)⟩, ⟨389, true, (92471/250000)⟩, ⟨139, true, (367827/1000000)⟩, ⟨245, true, (368859/1000000)⟩, ⟨48, true, (169007/500000)⟩, ⟨25, true, (184447/500000)⟩, ⟨134, true, (88339/125000)⟩, ⟨579, true, (131343/1000000)⟩, ⟨468, true, (76007/500000)⟩, ⟨56, false, (473423/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 38, 39, 47, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 98, [66, 10, 7], ⟨125, true, (240093/500000)⟩⟩, ⟨.polynomial 89, [68, 21, 7], ⟨258, true, (490551/1000000)⟩⟩, ⟨.polynomial 43, [68, 7, 33], ⟨259, true, (87897/200000)⟩⟩, ⟨.polynomial 46, [66, 65, 18], ⟨137, true, (145761/500000)⟩⟩, ⟨.polynomial 49, [61, 13, 19], ⟨146, true, (306839/1000000)⟩⟩, ⟨.polynomial 99, [14, 23, 58], ⟨469, true, (327551/1000000)⟩⟩, ⟨.polynomial 51, [20, 59, 58], ⟨689, true, (293541/1000000)⟩⟩, ⟨.polynomial 90, [8, 42], ⟨123, true, (45131/250000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (45131/250000)⟩, ⟨689, true, (293541/1000000)⟩, ⟨469, true, (327551/1000000)⟩, ⟨146, true, (306839/1000000)⟩, ⟨137, true, (145761/500000)⟩, ⟨259, true, (87897/200000)⟩, ⟨258, true, (490551/1000000)⟩, ⟨125, true, (240093/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 53, [5, 59], ⟨59, true, (87033/500000)⟩⟩, ⟨.polynomial 55, [31], ⟨134, false, (872139/1000000)⟩⟩, ⟨.polynomial 55, [40], ⟨145, false, (36661/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 24, 13, 28, 83, 37, 67], ⟨169, true, (92253/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 20, 85, 16, 84, 38, 68], ⟨179, true, (1527/12500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [46, 68, 24, 86, 41, 72, 45], ⟨478, true, (152723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [61, 7, 30, 85, 63, 5], ⟨56, false, (117871/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [59, 72, 25, 15, 7, 5], ⟨137, false, (467593/1000000)⟩⟩]
def state33 : List Endpoint := [⟨137, false, (467593/1000000)⟩, ⟨56, false, (117871/250000)⟩, ⟨478, true, (152723/1000000)⟩, ⟨179, true, (1527/12500)⟩, ⟨169, true, (92253/500000)⟩, ⟨145, false, (36661/125000)⟩, ⟨134, false, (872139/1000000)⟩, ⟨59, true, (87033/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 34, 21, 16, 86, 80, 41], ⟨378, true, (92987/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 10, 36, 37, 44, 76, 75], ⟨456, true, (92693/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 13, 81, 30, 52, 7], ⟨456, false, (67461/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [9, 14, 82, 31, 9], ⟨146, false, (537181/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 27, 16, 28, 96, 49, 95], ⟨27, true, (92381/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 36, 83, 84, 85, 45, 7], ⟨468, true, (153379/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 37, 31, 79, 80, 78, 45], ⟨579, true, (131839/1000000)⟩⟩, ⟨.polynomial 57, [78, 37], ⟨58, true, (707391/1000000)⟩⟩]
def state34 : List Endpoint := [⟨58, true, (707391/1000000)⟩, ⟨579, true, (131839/1000000)⟩, ⟨468, true, (153379/1000000)⟩, ⟨27, true, (92381/500000)⟩, ⟨146, false, (537181/1000000)⟩, ⟨456, false, (67461/250000)⟩, ⟨456, true, (92693/500000)⟩, ⟨378, true, (92987/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [35, 77], ⟨89, true, (88211/125000)⟩⟩, ⟨.polynomial 59, [90, 40], ⟨124, true, (176343/250000)⟩⟩, ⟨.polynomial 60, [88, 35], ⟨134, true, (708167/1000000)⟩⟩, ⟨.polynomial 91, [6, 100, 93], ⟨25, true, (185381/500000)⟩⟩, ⟨.polynomial 62, [102, 99, 6], ⟨48, true, (339379/1000000)⟩⟩, ⟨.polynomial 65, [98, 96, 11], ⟨245, true, (185693/500000)⟩⟩, ⟨.polynomial 92, [96, 35, 7], ⟨259, true, (439981/1000000)⟩⟩, ⟨.polynomial 69, [94, 92, 19], ⟨139, true, (185253/500000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (185253/500000)⟩, ⟨259, true, (439981/1000000)⟩, ⟨245, true, (185693/500000)⟩, ⟨48, true, (339379/1000000)⟩, ⟨25, true, (185381/500000)⟩, ⟨134, true, (708167/1000000)⟩, ⟨124, true, (176343/250000)⟩, ⟨89, true, (88211/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨139, true, (185253/500000)⟩, ⟨259, true, (439981/1000000)⟩, ⟨245, true, (185693/500000)⟩, ⟨48, true, (339379/1000000)⟩, ⟨25, true, (185381/500000)⟩, ⟨134, true, (708167/1000000)⟩, ⟨124, true, (176343/250000)⟩, ⟨89, true, (88211/125000)⟩, ⟨58, true, (707391/1000000)⟩, ⟨579, true, (131839/1000000)⟩, ⟨468, true, (153379/1000000)⟩, ⟨146, false, (537181/1000000)⟩, ⟨456, false, (67461/250000)⟩, ⟨378, true, (92987/500000)⟩, ⟨56, false, (117871/250000)⟩, ⟨478, true, (152723/1000000)⟩, ⟨179, true, (1527/12500)⟩, ⟨689, true, (293541/1000000)⟩, ⟨469, true, (327551/1000000)⟩, ⟨137, true, (145761/500000)⟩, ⟨258, true, (490551/1000000)⟩, ⟨125, true, (240093/500000)⟩, ⟨247, true, (294317/1000000)⟩, ⟨239, true, (453801/1000000)⟩, ⟨56, true, (145919/500000)⟩, ⟨39, true, (483491/1000000)⟩, ⟨279, true, (107571/500000)⟩, ⟨568, true, (64389/250000)⟩, ⟨346, true, (120979/500000)⟩, ⟨356, true, (173453/1000000)⟩, ⟨69, true, (260597/1000000)⟩, ⟨149, true, (128643/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12807119287/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 17, 18, 19, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37, 38, 44, 45, 48, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [13, 58, 50], ⟨389, true, (185987/500000)⟩⟩, ⟨.polynomial 71, [56, 16, 53], ⟨148, true, (338723/1000000)⟩⟩, ⟨.polynomial 73, [55, 11, 53], ⟨569, true, (317839/1000000)⟩⟩, ⟨.polynomial 93, [5, 34, 9, 59, 44], ⟨145, true, (129351/1000000)⟩⟩, ⟨.polynomial 13, [9, 58, 4, 0, 39], ⟨149, true, (64909/500000)⟩⟩, ⟨.polynomial 74, [77, 70, 29, 72, 17], ⟨26, true, (132631/1000000)⟩⟩, ⟨.polynomial 75, [73, 35, 71, 34, 18], ⟨236, true, (2237/15625)⟩⟩, ⟨.polynomial 76, [74, 34, 72, 17, 19], ⟨268, true, (70813/500000)⟩⟩]
def state36 : List Endpoint := [⟨268, true, (70813/500000)⟩, ⟨236, true, (2237/15625)⟩, ⟨26, true, (132631/1000000)⟩, ⟨149, true, (64909/500000)⟩, ⟨145, true, (129351/1000000)⟩, ⟨569, true, (317839/1000000)⟩, ⟨148, true, (338723/1000000)⟩, ⟨389, true, (185987/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 77, [75, 5, 73, 26, 20], ⟨269, true, (222429/1000000)⟩⟩, ⟨.polynomial 94, [31, 25, 35, 64, 47], ⟨479, true, (128037/1000000)⟩⟩, ⟨.polynomial 78, [78, 40, 9, 4, 33, 79, 47], ⟨36, true, (132087/1000000)⟩⟩, ⟨.polynomial 95, [80, 12, 28, 15, 18, 76, 51], ⟨69, true, (131477/500000)⟩⟩, ⟨.polynomial 79, [73, 76, 72, 33, 31, 77, 56], ⟨167, true, (53399/500000)⟩⟩, ⟨.polynomial 80, [63, 78, 30, 77, 64, 33, 52], ⟨678, true, (108327/1000000)⟩⟩, ⟨.polynomial 100, [16, 73, 70, 7, 15, 42, 55], ⟨356, true, (88027/500000)⟩⟩, ⟨.polynomial 24, [21, 75, 70, 8, 37, 76, 53], ⟨346, true, (121587/500000)⟩⟩]
def state37 : List Endpoint := [⟨346, true, (121587/500000)⟩, ⟨356, true, (88027/500000)⟩, ⟨678, true, (108327/1000000)⟩, ⟨167, true, (53399/500000)⟩, ⟨69, true, (131477/500000)⟩, ⟨36, true, (132087/1000000)⟩, ⟨479, true, (128037/1000000)⟩, ⟨269, true, (222429/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 81, [40, 74, 69, 41, 87, 75, 50], ⟨67, true, (21449/200000)⟩⟩, ⟨.polynomial 83, [23, 75, 72, 40, 39, 17, 53], ⟨127, true, (264747/1000000)⟩⟩, ⟨.polynomial 83, [24, 76, 73, 41, 40, 18, 56], ⟨349, true, (62017/125000)⟩⟩, ⟨.polynomial 26, [86, 77, 82, 0, 41, 78, 62], ⟨467, true, (109113/1000000)⟩⟩, ⟨.polynomial 84, [5, 75, 73, 25, 80, 16, 31], ⟨357, true, (7019/40000)⟩⟩, ⟨.polynomial 96, [23, 37, 77, 3, 22, 76, 62], ⟨157, true, (15817/125000)⟩⟩, ⟨.polynomial 34, [46, 72, 91, 31, 30, 73, 68], ⟨568, true, (64681/250000)⟩⟩, ⟨.polynomial 86, [25, 74, 88, 13, 90, 32, 35], ⟨279, true, (5439/25000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (5439/25000)⟩, ⟨568, true, (64681/250000)⟩, ⟨157, true, (15817/125000)⟩, ⟨357, true, (7019/40000)⟩, ⟨467, true, (109113/1000000)⟩, ⟨349, true, (62017/125000)⟩, ⟨127, true, (264747/1000000)⟩, ⟨67, true, (21449/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 35, [13, 7, 84], ⟨37, true, (83083/250000)⟩⟩, ⟨.polynomial 97, [14, 13, 84], ⟨39, true, (488041/1000000)⟩⟩, ⟨.polynomial 38, [97, 9, 79], ⟨56, true, (58649/200000)⟩⟩, ⟨.polynomial 88, [20, 18, 86], ⟨239, true, (458597/1000000)⟩⟩, ⟨.polynomial 42, [95, 91, 8], ⟨247, true, (295113/1000000)⟩⟩, ⟨.polynomial 98, [93, 11, 7], ⟨125, true, (484283/1000000)⟩⟩, ⟨.polynomial 89, [95, 22, 7], ⟨258, true, (9867/20000)⟩⟩, ⟨.polynomial 43, [95, 7, 40], ⟨259, true, (442399/1000000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (442399/1000000)⟩, ⟨258, true, (9867/20000)⟩, ⟨125, true, (484283/1000000)⟩, ⟨247, true, (295113/1000000)⟩, ⟨239, true, (458597/1000000)⟩, ⟨56, true, (58649/200000)⟩, ⟨39, true, (488041/1000000)⟩, ⟨37, true, (83083/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 46, [93, 92, 19], ⟨137, true, (146399/500000)⟩⟩, ⟨.polynomial 49, [88, 13, 20], ⟨146, true, (308911/1000000)⟩⟩, ⟨.polynomial 99, [14, 24, 85], ⟨469, true, (6603/20000)⟩⟩, ⟨.polynomial 51, [21, 86, 85], ⟨689, true, (294327/1000000)⟩⟩, ⟨.polynomial 90, [8, 69], ⟨123, true, (5701/31250)⟩⟩, ⟨.polynomial 53, [5, 86], ⟨59, true, (8761/50000)⟩⟩, ⟨.polynomial 55, [34], ⟨134, false, (870649/1000000)⟩⟩, ⟨.polynomial 55, [44], ⟨145, false, (291833/1000000)⟩⟩]
def state40 : List Endpoint := [⟨145, false, (291833/1000000)⟩, ⟨134, false, (870649/1000000)⟩, ⟨59, true, (8761/50000)⟩, ⟨123, true, (5701/31250)⟩, ⟨689, true, (294327/1000000)⟩, ⟨469, true, (6603/20000)⟩, ⟨146, true, (308911/1000000)⟩, ⟨137, true, (146399/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨145, false, (291833/1000000)⟩, ⟨134, false, (870649/1000000)⟩, ⟨59, true, (8761/50000)⟩, ⟨123, true, (5701/31250)⟩, ⟨689, true, (294327/1000000)⟩, ⟨469, true, (6603/20000)⟩, ⟨146, true, (308911/1000000)⟩, ⟨137, true, (146399/500000)⟩, ⟨258, true, (9867/20000)⟩, ⟨125, true, (484283/1000000)⟩, ⟨247, true, (295113/1000000)⟩, ⟨239, true, (458597/1000000)⟩, ⟨56, true, (58649/200000)⟩, ⟨39, true, (488041/1000000)⟩, ⟨37, true, (83083/250000)⟩, ⟨279, true, (5439/25000)⟩, ⟨568, true, (64681/250000)⟩, ⟨157, true, (15817/125000)⟩, ⟨357, true, (7019/40000)⟩, ⟨467, true, (109113/1000000)⟩, ⟨127, true, (264747/1000000)⟩, ⟨67, true, (21449/200000)⟩, ⟨346, true, (121587/500000)⟩, ⟨356, true, (88027/500000)⟩, ⟨678, true, (108327/1000000)⟩, ⟨167, true, (53399/500000)⟩, ⟨69, true, (131477/500000)⟩, ⟨36, true, (132087/1000000)⟩, ⟨479, true, (128037/1000000)⟩, ⟨269, true, (222429/1000000)⟩, ⟨268, true, (70813/500000)⟩, ⟨149, true, (64909/500000)⟩, ⟨569, true, (317839/1000000)⟩, ⟨148, true, (338723/1000000)⟩, ⟨389, true, (185987/500000)⟩, ⟨139, true, (185253/500000)⟩, ⟨245, true, (185693/500000)⟩, ⟨48, true, (339379/1000000)⟩, ⟨25, true, (185381/500000)⟩, ⟨468, true, (153379/1000000)⟩, ⟨56, false, (117871/250000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 37, 38, 39, 40, 42, 43, 44, 50, 54, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 23, 12, 27, 78, 35, 62], ⟨169, true, (46461/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 19, 80, 15, 79, 36, 63], ⟨179, true, (30611/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [42, 63, 23, 81, 39, 67, 41], ⟨478, true, (153507/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [57, 7, 29, 80, 58, 5], ⟨56, false, (29411/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [55, 67, 24, 14, 7, 5], ⟨137, false, (58221/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 33, 20, 15, 81, 75, 39], ⟨378, true, (186929/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 10, 35, 36, 42, 71, 70], ⟨456, true, (93241/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 13, 76, 29, 48, 7], ⟨456, false, (134679/500000)⟩⟩]
def state41 : List Endpoint := [⟨456, false, (134679/500000)⟩, ⟨456, true, (93241/500000)⟩, ⟨378, true, (186929/1000000)⟩, ⟨137, false, (58221/125000)⟩, ⟨56, false, (29411/62500)⟩, ⟨478, true, (153507/1000000)⟩, ⟨179, true, (30611/250000)⟩, ⟨169, true, (46461/250000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [9, 14, 77, 30, 9], ⟨146, false, (21379/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [53, 26, 16, 27, 91, 47, 90], ⟨27, true, (46447/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 35, 78, 79, 80, 43, 7], ⟨468, true, (30829/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 36, 30, 74, 75, 73, 43], ⟨579, true, (66061/500000)⟩⟩, ⟨.polynomial 57, [73, 36], ⟨58, true, (708177/1000000)⟩⟩, ⟨.polynomial 58, [34, 72], ⟨89, true, (141419/200000)⟩⟩, ⟨.polynomial 59, [85, 39], ⟨124, true, (88331/125000)⟩⟩, ⟨.polynomial 60, [83, 34], ⟨134, true, (708963/1000000)⟩⟩]
def state42 : List Endpoint := [⟨134, true, (708963/1000000)⟩, ⟨124, true, (88331/125000)⟩, ⟨89, true, (141419/200000)⟩, ⟨58, true, (708177/1000000)⟩, ⟨579, true, (66061/500000)⟩, ⟨468, true, (30829/200000)⟩, ⟨27, true, (46447/250000)⟩, ⟨146, false, (21379/40000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 91, [6, 95, 88], ⟨25, true, (92947/250000)⟩⟩, ⟨.polynomial 62, [97, 94, 6], ⟨48, true, (68029/200000)⟩⟩, ⟨.polynomial 65, [93, 91, 11], ⟨245, true, (186241/500000)⟩⟩, ⟨.polynomial 92, [91, 34, 7], ⟨259, true, (221341/500000)⟩⟩, ⟨.polynomial 69, [89, 87, 19], ⟨139, true, (92961/250000)⟩⟩, ⟨.polynomial 70, [15, 87, 79], ⟨389, true, (372929/1000000)⟩⟩, ⟨.polynomial 71, [85, 19, 82], ⟨148, true, (339507/1000000)⟩⟩, ⟨.polynomial 73, [84, 11, 82], ⟨569, true, (159061/500000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (159061/500000)⟩, ⟨148, true, (339507/1000000)⟩, ⟨389, true, (372929/1000000)⟩, ⟨139, true, (92961/250000)⟩, ⟨259, true, (221341/500000)⟩, ⟨245, true, (186241/500000)⟩, ⟨48, true, (68029/200000)⟩, ⟨25, true, (92947/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨569, true, (159061/500000)⟩, ⟨148, true, (339507/1000000)⟩, ⟨389, true, (372929/1000000)⟩, ⟨139, true, (92961/250000)⟩, ⟨259, true, (221341/500000)⟩, ⟨245, true, (186241/500000)⟩, ⟨48, true, (68029/200000)⟩, ⟨25, true, (92947/250000)⟩, ⟨134, true, (708963/1000000)⟩, ⟨124, true, (88331/125000)⟩, ⟨89, true, (141419/200000)⟩, ⟨58, true, (708177/1000000)⟩, ⟨579, true, (66061/500000)⟩, ⟨468, true, (30829/200000)⟩, ⟨146, false, (21379/40000)⟩, ⟨456, false, (134679/500000)⟩, ⟨56, false, (29411/62500)⟩, ⟨179, true, (30611/250000)⟩, ⟨689, true, (294327/1000000)⟩, ⟨469, true, (6603/20000)⟩, ⟨137, true, (146399/500000)⟩, ⟨258, true, (9867/20000)⟩, ⟨125, true, (484283/1000000)⟩, ⟨247, true, (295113/1000000)⟩, ⟨239, true, (458597/1000000)⟩, ⟨56, true, (58649/200000)⟩, ⟨39, true, (488041/1000000)⟩, ⟨279, true, (5439/25000)⟩, ⟨568, true, (64681/250000)⟩, ⟨346, true, (121587/500000)⟩, ⟨356, true, (88027/500000)⟩, ⟨69, true, (131477/500000)⟩, ⟨149, true, (64909/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 22, 28, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 46, 47, 50, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 93, [5, 32, 9, 56, 42], ⟨145, true, (130147/1000000)⟩⟩, ⟨.polynomial 101, [58, 1, 57, 29, 16], ⟨589, true, (49791/250000)⟩⟩, ⟨.polynomial 13, [10, 56, 5, 1, 38], ⟨149, true, (130437/1000000)⟩⟩, ⟨.polynomial 74, [75, 68, 28, 70, 18], ⟨26, true, (133357/1000000)⟩⟩, ⟨.polynomial 75, [71, 34, 69, 33, 19], ⟨236, true, (18093/125000)⟩⟩, ⟨.polynomial 76, [72, 33, 70, 18, 20], ⟨268, true, (142549/1000000)⟩⟩, ⟨.polynomial 77, [73, 6, 71, 25, 21], ⟨269, true, (8953/40000)⟩⟩, ⟨.polynomial 94, [30, 24, 34, 62, 46], ⟨479, true, (25793/200000)⟩⟩]
def state44 : List Endpoint := [⟨479, true, (25793/200000)⟩, ⟨269, true, (8953/40000)⟩, ⟨268, true, (142549/1000000)⟩, ⟨236, true, (18093/125000)⟩, ⟨26, true, (133357/1000000)⟩, ⟨149, true, (130437/1000000)⟩, ⟨589, true, (49791/250000)⟩, ⟨145, true, (130147/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 78, [76, 39, 10, 4, 32, 77, 46], ⟨36, true, (1333/10000)⟩⟩, ⟨.polynomial 95, [78, 13, 27, 16, 19, 74, 50], ⟨69, true, (52829/200000)⟩⟩, ⟨.polynomial 79, [71, 74, 70, 32, 30, 75, 55], ⟨167, true, (107461/1000000)⟩⟩, ⟨.polynomial 80, [61, 76, 29, 75, 62, 32, 51], ⟨678, true, (10877/100000)⟩⟩, ⟨.polynomial 100, [17, 71, 68, 7, 16, 41, 54], ⟨356, true, (177697/1000000)⟩⟩, ⟨.polynomial 24, [22, 73, 68, 8, 36, 74, 52], ⟨346, true, (4879/20000)⟩⟩, ⟨.polynomial 81, [39, 72, 67, 40, 85, 73, 49], ⟨67, true, (107981/1000000)⟩⟩, ⟨.polynomial 83, [24, 73, 70, 39, 38, 18, 52], ⟨127, true, (133139/500000)⟩⟩]
def state45 : List Endpoint := [⟨127, true, (133139/500000)⟩, ⟨67, true, (107981/1000000)⟩, ⟨346, true, (4879/20000)⟩, ⟨356, true, (177697/1000000)⟩, ⟨678, true, (10877/100000)⟩, ⟨167, true, (107461/1000000)⟩, ⟨69, true, (52829/200000)⟩, ⟨36, true, (1333/10000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 83, [25, 74, 71, 40, 39, 19, 55], ⟨349, true, (249503/500000)⟩⟩, ⟨.polynomial 26, [84, 75, 80, 0, 40, 76, 61], ⟨467, true, (54783/500000)⟩⟩, ⟨.polynomial 84, [5, 73, 71, 26, 78, 17, 32], ⟨357, true, (88463/500000)⟩⟩, ⟨.polynomial 96, [24, 36, 75, 3, 23, 74, 61], ⟨157, true, (63629/500000)⟩⟩, ⟨.polynomial 86, [25, 71, 85, 12, 87, 32, 35], ⟨279, true, (218749/1000000)⟩⟩, ⟨.polynomial 35, [12, 6, 81], ⟨37, true, (334281/1000000)⟩⟩, ⟨.polynomial 97, [13, 12, 81], ⟨39, true, (98089/200000)⟩⟩, ⟨.polynomial 38, [94, 8, 76], ⟨56, true, (293981/1000000)⟩⟩]
def state46 : List Endpoint := [⟨56, true, (293981/1000000)⟩, ⟨39, true, (98089/200000)⟩, ⟨37, true, (334281/1000000)⟩, ⟨279, true, (218749/1000000)⟩, ⟨157, true, (63629/500000)⟩, ⟨357, true, (88463/500000)⟩, ⟨467, true, (54783/500000)⟩, ⟨349, true, (249503/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 88, [19, 17, 83], ⟨239, true, (461569/1000000)⟩⟩, ⟨.polynomial 42, [92, 88, 7], ⟨247, true, (147783/500000)⟩⟩, ⟨.polynomial 98, [90, 10, 6], ⟨125, true, (60817/125000)⟩⟩, ⟨.polynomial 43, [91, 6, 39], ⟨259, true, (443871/1000000)⟩⟩, ⟨.polynomial 46, [89, 88, 17], ⟨137, true, (293461/1000000)⟩⟩, ⟨.polynomial 49, [84, 11, 18], ⟨146, true, (310027/1000000)⟩⟩, ⟨.polynomial 99, [12, 22, 81], ⟨469, true, (331531/1000000)⟩⟩, ⟨.polynomial 51, [19, 82, 81], ⟨689, true, (29477/100000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (29477/100000)⟩, ⟨469, true, (331531/1000000)⟩, ⟨146, true, (310027/1000000)⟩, ⟨137, true, (293461/1000000)⟩, ⟨259, true, (443871/1000000)⟩, ⟨125, true, (60817/125000)⟩, ⟨247, true, (147783/500000)⟩, ⟨239, true, (461569/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 90, [7, 66], ⟨123, true, (36723/200000)⟩⟩, ⟨.polynomial 53, [5, 82], ⟨59, true, (175803/1000000)⟩⟩, ⟨.polynomial 55, [33], ⟨134, false, (869853/1000000)⟩⟩, ⟨.polynomial 55, [43], ⟨145, false, (291037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 23, 12, 27, 106, 39, 90], ⟨169, true, (7461/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [85, 18, 108, 15, 107, 40, 91], ⟨179, true, (61293/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 91, 23, 109, 44, 95, 51], ⟨478, true, (153927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [85, 7, 29, 108, 86, 5], ⟨56, false, (470071/1000000)⟩⟩]
def state48 : List Endpoint := [⟨56, false, (470071/1000000)⟩, ⟨478, true, (153927/1000000)⟩, ⟨179, true, (61293/500000)⟩, ⟨169, true, (7461/40000)⟩, ⟨145, false, (291037/1000000)⟩, ⟨134, false, (869853/1000000)⟩, ⟨59, true, (175803/1000000)⟩, ⟨123, true, (36723/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨56, false, (470071/1000000)⟩, ⟨478, true, (153927/1000000)⟩, ⟨179, true, (61293/500000)⟩, ⟨169, true, (7461/40000)⟩, ⟨145, false, (291037/1000000)⟩, ⟨134, false, (869853/1000000)⟩, ⟨123, true, (36723/200000)⟩, ⟨689, true, (29477/100000)⟩, ⟨469, true, (331531/1000000)⟩, ⟨146, true, (310027/1000000)⟩, ⟨137, true, (293461/1000000)⟩, ⟨125, true, (60817/125000)⟩, ⟨247, true, (147783/500000)⟩, ⟨239, true, (461569/1000000)⟩, ⟨56, true, (293981/1000000)⟩, ⟨39, true, (98089/200000)⟩, ⟨279, true, (218749/1000000)⟩, ⟨157, true, (63629/500000)⟩, ⟨357, true, (88463/500000)⟩, ⟨467, true, (54783/500000)⟩, ⟨127, true, (133139/500000)⟩, ⟨67, true, (107981/1000000)⟩, ⟨346, true, (4879/20000)⟩, ⟨356, true, (177697/1000000)⟩, ⟨678, true, (10877/100000)⟩, ⟨167, true, (107461/1000000)⟩, ⟨69, true, (52829/200000)⟩, ⟨479, true, (25793/200000)⟩, ⟨269, true, (8953/40000)⟩, ⟨268, true, (142549/1000000)⟩, ⟨149, true, (130437/1000000)⟩, ⟨589, true, (49791/250000)⟩, ⟨569, true, (159061/500000)⟩, ⟨148, true, (339507/1000000)⟩, ⟨389, true, (372929/1000000)⟩, ⟨245, true, (186241/500000)⟩, ⟨25, true, (92947/250000)⟩, ⟨58, true, (708177/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 37, 38, 40, 41, 42, 45, 47, 51, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [51, 7, 26, 74, 37, 31], ⟨568, true, (8103/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [49, 61, 21, 13, 7, 6], ⟨137, false, (464749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 29, 18, 14, 75, 69, 36], ⟨378, true, (37479/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [46, 10, 31, 32, 38, 65, 64], ⟨456, true, (186991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 13, 70, 26, 42, 8], ⟨456, false, (8409/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [10, 14, 71, 27, 10], ⟨146, false, (532903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [47, 23, 16, 24, 85, 42, 84], ⟨27, true, (186341/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 32, 72, 73, 74, 40, 8], ⟨468, true, (3863/25000)⟩⟩]
def state49 : List Endpoint := [⟨468, true, (3863/25000)⟩, ⟨27, true, (186341/1000000)⟩, ⟨146, false, (532903/1000000)⟩, ⟨456, false, (8409/31250)⟩, ⟨456, true, (186991/1000000)⟩, ⟨378, true, (37479/200000)⟩, ⟨137, false, (464749/1000000)⟩, ⟨568, true, (8103/31250)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 33, 27, 68, 69, 67, 40], ⟨579, true, (132287/1000000)⟩⟩, ⟨.polynomial 57, [67, 33], ⟨58, true, (35431/50000)⟩⟩, ⟨.polynomial 58, [31, 66], ⟨89, true, (707831/1000000)⟩⟩, ⟨.polynomial 59, [79, 36], ⟨124, true, (707311/1000000)⟩⟩, ⟨.polynomial 60, [77, 31], ⟨134, true, (88677/125000)⟩⟩, ⟨.polynomial 91, [6, 89, 82], ⟨25, true, (372341/1000000)⟩⟩, ⟨.polynomial 62, [91, 88, 6], ⟨48, true, (8513/25000)⟩⟩, ⟨.polynomial 65, [87, 85, 11], ⟨245, true, (372991/1000000)⟩⟩]
def state50 : List Endpoint := [⟨245, true, (372991/1000000)⟩, ⟨48, true, (8513/25000)⟩, ⟨25, true, (372341/1000000)⟩, ⟨134, true, (88677/125000)⟩, ⟨124, true, (707311/1000000)⟩, ⟨89, true, (707831/1000000)⟩, ⟨58, true, (35431/50000)⟩, ⟨579, true, (132287/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 67, [86, 45, 15], ⟨258, true, (98969/200000)⟩⟩, ⟨.polynomial 92, [86, 33, 8], ⟨259, true, (111009/250000)⟩⟩, ⟨.polynomial 69, [84, 82, 21], ⟨139, true, (14901/40000)⟩⟩, ⟨.polynomial 70, [16, 82, 74], ⟨389, true, (74679/200000)⟩⟩, ⟨.polynomial 71, [80, 21, 77], ⟨148, true, (339927/1000000)⟩⟩, ⟨.polynomial 73, [79, 12, 77], ⟨569, true, (318287/1000000)⟩⟩, ⟨.polynomial 93, [6, 52, 10, 83, 69], ⟨145, true, (32639/250000)⟩⟩, ⟨.polynomial 101, [85, 1, 84, 22, 18], ⟨589, true, (199619/1000000)⟩⟩]
def state51 : List Endpoint := [⟨589, true, (199619/1000000)⟩, ⟨145, true, (32639/250000)⟩, ⟨569, true, (318287/1000000)⟩, ⟨148, true, (339927/1000000)⟩, ⟨389, true, (74679/200000)⟩, ⟨139, true, (14901/40000)⟩, ⟨259, true, (111009/250000)⟩, ⟨258, true, (98969/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 13, [11, 83, 5, 1, 65], ⟨149, true, (3269/25000)⟩⟩, ⟨.polynomial 74, [102, 95, 39, 97, 20], ⟨26, true, (26749/200000)⟩⟩, ⟨.polynomial 75, [98, 49, 96, 48, 21], ⟨236, true, (72863/500000)⟩⟩, ⟨.polynomial 76, [99, 26, 97, 19, 22], ⟨268, true, (143019/1000000)⟩⟩, ⟨.polynomial 77, [100, 6, 98, 36, 23], ⟨269, true, (28073/125000)⟩⟩, ⟨.polynomial 94, [41, 31, 45, 89, 73], ⟨479, true, (129441/1000000)⟩⟩, ⟨.polynomial 78, [103, 56, 10, 4, 43, 104, 73], ⟨36, true, (66989/500000)⟩⟩, ⟨.polynomial 95, [105, 13, 38, 17, 20, 101, 77], ⟨69, true, (132391/500000)⟩⟩]
def state52 : List Endpoint := [⟨69, true, (132391/500000)⟩, ⟨36, true, (66989/500000)⟩, ⟨479, true, (129441/1000000)⟩, ⟨269, true, (28073/125000)⟩, ⟨268, true, (143019/1000000)⟩, ⟨236, true, (72863/500000)⟩, ⟨26, true, (26749/200000)⟩, ⟨149, true, (3269/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨69, true, (132391/500000)⟩, ⟨36, true, (66989/500000)⟩, ⟨479, true, (129441/1000000)⟩, ⟨269, true, (28073/125000)⟩, ⟨268, true, (143019/1000000)⟩, ⟨236, true, (72863/500000)⟩, ⟨149, true, (3269/25000)⟩, ⟨589, true, (199619/1000000)⟩, ⟨145, true, (32639/250000)⟩, ⟨569, true, (318287/1000000)⟩, ⟨148, true, (339927/1000000)⟩, ⟨389, true, (74679/200000)⟩, ⟨139, true, (14901/40000)⟩, ⟨259, true, (111009/250000)⟩, ⟨258, true, (98969/200000)⟩, ⟨245, true, (372991/1000000)⟩, ⟨48, true, (8513/25000)⟩, ⟨25, true, (372341/1000000)⟩, ⟨134, true, (88677/125000)⟩, ⟨124, true, (707311/1000000)⟩, ⟨58, true, (35431/50000)⟩, ⟨579, true, (132287/1000000)⟩, ⟨468, true, (3863/25000)⟩, ⟨146, false, (532903/1000000)⟩, ⟨456, false, (8409/31250)⟩, ⟨56, false, (470071/1000000)⟩, ⟨179, true, (61293/500000)⟩, ⟨689, true, (29477/100000)⟩, ⟨137, true, (293461/1000000)⟩, ⟨125, true, (60817/125000)⟩, ⟨247, true, (147783/500000)⟩, ⟨239, true, (461569/1000000)⟩, ⟨56, true, (293981/1000000)⟩, ⟨39, true, (98089/200000)⟩, ⟨346, true, (4879/20000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (9692072128393/15687500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 32, 34, 39, 42, 43, 44, 45, 46, 47, 54, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 79, [63, 66, 62, 29, 28, 67, 47], ⟨167, true, (53911/500000)⟩⟩, ⟨.polynomial 80, [53, 68, 28, 67, 54, 15, 43], ⟨678, true, (109009/1000000)⟩⟩, ⟨.polynomial 100, [17, 63, 60, 7, 15, 36, 46], ⟨356, true, (2791/15625)⟩⟩, ⟨.polynomial 24, [22, 65, 60, 8, 33, 66, 44], ⟨346, true, (61099/250000)⟩⟩, ⟨.polynomial 81, [36, 64, 59, 37, 77, 65, 41], ⟨67, true, (108369/1000000)⟩⟩, ⟨.polynomial 83, [24, 65, 62, 36, 35, 17, 44], ⟨127, true, (133571/500000)⟩⟩, ⟨.polynomial 83, [25, 66, 63, 37, 36, 18, 47], ⟨349, true, (801/1600)⟩⟩, ⟨.polynomial 26, [76, 67, 72, 0, 37, 68, 53], ⟨467, true, (54911/500000)⟩⟩]
def state53 : List Endpoint := [⟨467, true, (54911/500000)⟩, ⟨349, true, (801/1600)⟩, ⟨127, true, (133571/500000)⟩, ⟨67, true, (108369/1000000)⟩, ⟨346, true, (61099/250000)⟩, ⟨356, true, (2791/15625)⟩, ⟨678, true, (109009/1000000)⟩, ⟨167, true, (53911/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 84, [5, 65, 63, 26, 70, 16, 31], ⟨357, true, (177761/1000000)⟩⟩, ⟨.polynomial 96, [24, 35, 67, 3, 22, 66, 53], ⟨157, true, (1021/8000)⟩⟩, ⟨.polynomial 86, [25, 63, 77, 12, 79, 31, 34], ⟨279, true, (109683/500000)⟩⟩, ⟨.polynomial 35, [12, 6, 73], ⟨37, true, (335347/1000000)⟩⟩, ⟨.polynomial 97, [13, 12, 73], ⟨39, true, (6147/12500)⟩⟩, ⟨.polynomial 38, [86, 8, 68], ⟨56, true, (294369/1000000)⟩⟩, ⟨.polynomial 88, [19, 17, 75], ⟨239, true, (46331/100000)⟩⟩, ⟨.polynomial 42, [84, 80, 7], ⟨247, true, (147911/500000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (147911/500000)⟩, ⟨239, true, (46331/100000)⟩, ⟨56, true, (294369/1000000)⟩, ⟨39, true, (6147/12500)⟩, ⟨37, true, (335347/1000000)⟩, ⟨279, true, (109683/500000)⟩, ⟨157, true, (1021/8000)⟩, ⟨357, true, (177761/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 98, [82, 10, 6], ⟨125, true, (487767/1000000)⟩⟩, ⟨.polynomial 43, [83, 6, 38], ⟨259, true, (444653/1000000)⟩⟩, ⟨.polynomial 46, [81, 80, 17], ⟨137, true, (146911/500000)⟩⟩, ⟨.polynomial 49, [76, 11, 18], ⟨146, true, (77661/250000)⟩⟩, ⟨.polynomial 99, [12, 22, 73], ⟨469, true, (332263/1000000)⟩⟩, ⟨.polynomial 51, [19, 74, 73], ⟨689, true, (295009/1000000)⟩⟩, ⟨.polynomial 90, [7, 58], ⟨123, true, (184307/1000000)⟩⟩, ⟨.polynomial 53, [5, 74], ⟨59, true, (176113/1000000)⟩⟩]
def state55 : List Endpoint := [⟨59, true, (176113/1000000)⟩, ⟨123, true, (184307/1000000)⟩, ⟨689, true, (295009/1000000)⟩, ⟨469, true, (332263/1000000)⟩, ⟨146, true, (77661/250000)⟩, ⟨137, true, (146911/500000)⟩, ⟨259, true, (444653/1000000)⟩, ⟨125, true, (487767/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 55, [32], ⟨134, false, (217361/250000)⟩⟩, ⟨.polynomial 55, [43], ⟨145, false, (36323/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 23, 12, 27, 98, 38, 82], ⟨169, true, (186877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 18, 100, 15, 99, 39, 83], ⟨179, true, (61329/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 83, 23, 101, 44, 87, 50], ⟨478, true, (154141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [77, 7, 29, 100, 78, 5], ⟨56, false, (469799/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [78, 8, 30, 101, 50, 37], ⟨568, true, (129843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [76, 88, 25, 15, 8, 6], ⟨137, false, (232097/500000)⟩⟩]
def state56 : List Endpoint := [⟨137, false, (232097/500000)⟩, ⟨568, true, (129843/500000)⟩, ⟨56, false, (469799/1000000)⟩, ⟨478, true, (154141/1000000)⟩, ⟨179, true, (61329/500000)⟩, ⟨169, true, (186877/1000000)⟩, ⟨145, false, (36323/125000)⟩, ⟨134, false, (217361/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨137, false, (232097/500000)⟩, ⟨568, true, (129843/500000)⟩, ⟨56, false, (469799/1000000)⟩, ⟨478, true, (154141/1000000)⟩, ⟨179, true, (61329/500000)⟩, ⟨169, true, (186877/1000000)⟩, ⟨145, false, (36323/125000)⟩, ⟨134, false, (217361/250000)⟩, ⟨689, true, (295009/1000000)⟩, ⟨469, true, (332263/1000000)⟩, ⟨146, true, (77661/250000)⟩, ⟨137, true, (146911/500000)⟩, ⟨125, true, (487767/1000000)⟩, ⟨247, true, (147911/500000)⟩, ⟨239, true, (46331/100000)⟩, ⟨56, true, (294369/1000000)⟩, ⟨39, true, (6147/12500)⟩, ⟨279, true, (109683/500000)⟩, ⟨157, true, (1021/8000)⟩, ⟨357, true, (177761/1000000)⟩, ⟨467, true, (54911/500000)⟩, ⟨67, true, (108369/1000000)⟩, ⟨346, true, (61099/250000)⟩, ⟨356, true, (2791/15625)⟩, ⟨678, true, (109009/1000000)⟩, ⟨167, true, (53911/500000)⟩, ⟨69, true, (132391/500000)⟩, ⟨479, true, (129441/1000000)⟩, ⟨269, true, (28073/125000)⟩, ⟨268, true, (143019/1000000)⟩, ⟨149, true, (3269/25000)⟩, ⟨569, true, (318287/1000000)⟩, ⟨148, true, (339927/1000000)⟩, ⟨389, true, (74679/200000)⟩, ⟨245, true, (372991/1000000)⟩, ⟨25, true, (372341/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51602916373/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 41, 42, 43, 47, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [45, 27, 17, 13, 69, 63, 33], ⟨378, true, (93817/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [42, 9, 29, 30, 35, 59, 58], ⟨456, true, (93619/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 12, 64, 24, 38, 8], ⟨456, false, (33617/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [10, 13, 65, 25, 10], ⟨146, false, (33253/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [43, 22, 15, 23, 79, 39, 78], ⟨27, true, (186641/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 30, 66, 67, 68, 37, 8], ⟨468, true, (967/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 31, 26, 62, 63, 61, 37], ⟨579, true, (132379/1000000)⟩⟩, ⟨.polynomial 57, [61, 31], ⟨58, true, (708859/1000000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (708859/1000000)⟩, ⟨579, true, (132379/1000000)⟩, ⟨468, true, (967/6250)⟩, ⟨27, true, (186641/1000000)⟩, ⟨146, false, (33253/62500)⟩, ⟨456, false, (33617/125000)⟩, ⟨456, true, (93619/500000)⟩, ⟨378, true, (93817/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 58, [29, 60], ⟨89, true, (708219/1000000)⟩⟩, ⟨.polynomial 59, [73, 34], ⟨124, true, (88459/125000)⟩⟩, ⟨.polynomial 60, [71, 30], ⟨134, true, (88709/125000)⟩⟩, ⟨.polynomial 91, [6, 83, 76], ⟨25, true, (372641/1000000)⟩⟩, ⟨.polynomial 62, [85, 82, 6], ⟨48, true, (4259/12500)⟩⟩, ⟨.polynomial 65, [81, 79, 11], ⟨245, true, (186619/500000)⟩⟩, ⟨.polynomial 67, [80, 43, 15], ⟨258, true, (99141/200000)⟩⟩, ⟨.polynomial 92, [80, 32, 8], ⟨259, true, (88949/200000)⟩⟩]
def state58 : List Endpoint := [⟨259, true, (88949/200000)⟩, ⟨258, true, (99141/200000)⟩, ⟨245, true, (186619/500000)⟩, ⟨48, true, (4259/12500)⟩, ⟨25, true, (372641/1000000)⟩, ⟨134, true, (88709/125000)⟩, ⟨124, true, (88459/125000)⟩, ⟨89, true, (708219/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 69, [78, 76, 21], ⟨139, true, (372877/1000000)⟩⟩, ⟨.polynomial 70, [16, 76, 68], ⟨389, true, (186817/500000)⟩⟩, ⟨.polynomial 71, [74, 21, 71], ⟨148, true, (340141/1000000)⟩⟩, ⟨.polynomial 73, [73, 12, 71], ⟨569, true, (318379/1000000)⟩⟩, ⟨.polynomial 93, [6, 50, 10, 77, 65], ⟨145, true, (8173/62500)⟩⟩, ⟨.polynomial 101, [79, 1, 78, 22, 18], ⟨589, true, (199899/1000000)⟩⟩, ⟨.polynomial 13, [11, 77, 5, 1, 61], ⟨149, true, (13093/100000)⟩⟩, ⟨.polynomial 74, [96, 89, 38, 91, 20], ⟨26, true, (66977/500000)⟩⟩]
def state59 : List Endpoint := [⟨26, true, (66977/500000)⟩, ⟨149, true, (13093/100000)⟩, ⟨589, true, (199899/1000000)⟩, ⟨145, true, (8173/62500)⟩, ⟨569, true, (318379/1000000)⟩, ⟨148, true, (340141/1000000)⟩, ⟨389, true, (186817/500000)⟩, ⟨139, true, (372877/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 75, [92, 47, 90, 46, 21], ⟨236, true, (146283/1000000)⟩⟩, ⟨.polynomial 76, [93, 26, 91, 19, 22], ⟨268, true, (17913/125000)⟩⟩, ⟨.polynomial 77, [94, 6, 92, 35, 23], ⟨269, true, (56249/250000)⟩⟩, ⟨.polynomial 94, [40, 31, 44, 83, 69], ⟨479, true, (129693/1000000)⟩⟩, ⟨.polynomial 78, [97, 54, 10, 4, 42, 98, 69], ⟨36, true, (33589/250000)⟩⟩, ⟨.polynomial 95, [99, 13, 37, 17, 20, 95, 73], ⟨69, true, (66281/250000)⟩⟩, ⟨.polynomial 79, [92, 95, 91, 42, 41, 96, 78], ⟨167, true, (54009/500000)⟩⟩, ⟨.polynomial 80, [82, 97, 39, 96, 83, 16, 74], ⟨678, true, (21829/200000)⟩⟩]
def state60 : List Endpoint := [⟨678, true, (21829/200000)⟩, ⟨167, true, (54009/500000)⟩, ⟨69, true, (66281/250000)⟩, ⟨36, true, (33589/250000)⟩, ⟨479, true, (129693/1000000)⟩, ⟨269, true, (56249/250000)⟩, ⟨268, true, (17913/125000)⟩, ⟨236, true, (146283/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨678, true, (21829/200000)⟩, ⟨167, true, (54009/500000)⟩, ⟨69, true, (66281/250000)⟩, ⟨36, true, (33589/250000)⟩, ⟨479, true, (129693/1000000)⟩, ⟨269, true, (56249/250000)⟩, ⟨268, true, (17913/125000)⟩, ⟨236, true, (146283/1000000)⟩, ⟨149, true, (13093/100000)⟩, ⟨589, true, (199899/1000000)⟩, ⟨145, true, (8173/62500)⟩, ⟨569, true, (318379/1000000)⟩, ⟨148, true, (340141/1000000)⟩, ⟨389, true, (186817/500000)⟩, ⟨139, true, (372877/1000000)⟩, ⟨259, true, (88949/200000)⟩, ⟨245, true, (186619/500000)⟩, ⟨48, true, (4259/12500)⟩, ⟨134, true, (88709/125000)⟩, ⟨124, true, (88459/125000)⟩, ⟨58, true, (708859/1000000)⟩, ⟨579, true, (132379/1000000)⟩, ⟨468, true, (967/6250)⟩, ⟨146, false, (33253/62500)⟩, ⟨456, false, (33617/125000)⟩, ⟨56, false, (469799/1000000)⟩, ⟨179, true, (61329/500000)⟩, ⟨247, true, (147911/500000)⟩, ⟨239, true, (46331/100000)⟩, ⟨56, true, (294369/1000000)⟩, ⟨39, true, (6147/12500)⟩, ⟨346, true, (61099/250000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (38656757449469/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 25, 26, 28, 29, 34, 36, 45, 46, 47, 48, 54, 68, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 100, [16, 53, 50, 7, 15, 31, 39], ⟨356, true, (179133/1000000)⟩⟩, ⟨.polynomial 24, [20, 55, 50, 8, 28, 56, 38], ⟨346, true, (122323/500000)⟩⟩, ⟨.polynomial 81, [31, 54, 49, 32, 67, 55, 36], ⟨67, true, (108579/1000000)⟩⟩, ⟨.polynomial 83, [22, 55, 52, 31, 30, 17, 38], ⟨127, true, (2141/8000)⟩⟩, ⟨.polynomial 83, [23, 56, 53, 32, 31, 18, 41], ⟨349, true, (501529/1000000)⟩⟩, ⟨.polynomial 26, [66, 57, 62, 0, 32, 58, 46], ⟨467, true, (21993/200000)⟩⟩, ⟨.polynomial 84, [5, 55, 53, 24, 60, 16, 29], ⟨357, true, (178217/1000000)⟩⟩, ⟨.polynomial 96, [23, 33, 57, 3, 22, 56, 46], ⟨157, true, (127817/1000000)⟩⟩]
def state61 : List Endpoint := [⟨157, true, (127817/1000000)⟩, ⟨357, true, (178217/1000000)⟩, ⟨467, true, (21993/200000)⟩, ⟨349, true, (501529/1000000)⟩, ⟨127, true, (2141/8000)⟩, ⟨67, true, (108579/1000000)⟩, ⟨346, true, (122323/500000)⟩, ⟨356, true, (179133/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 86, [24, 54, 67, 12, 69, 29, 32], ⟨279, true, (109847/500000)⟩⟩, ⟨.polynomial 35, [12, 6, 63], ⟨37, true, (67187/200000)⟩⟩, ⟨.polynomial 97, [13, 12, 63], ⟨39, true, (1539/3125)⟩⟩, ⟨.polynomial 38, [76, 8, 58], ⟨56, true, (294579/1000000)⟩⟩, ⟨.polynomial 88, [19, 17, 65], ⟨239, true, (464279/1000000)⟩⟩, ⟨.polynomial 42, [74, 70, 7], ⟨247, true, (59193/200000)⟩⟩, ⟨.polynomial 98, [72, 10, 6], ⟨125, true, (244221/500000)⟩⟩, ⟨.polynomial 46, [70, 69, 16], ⟨137, true, (147009/500000)⟩⟩]
def state62 : List Endpoint := [⟨137, true, (147009/500000)⟩, ⟨125, true, (244221/500000)⟩, ⟨247, true, (59193/200000)⟩, ⟨239, true, (464279/1000000)⟩, ⟨56, true, (294579/1000000)⟩, ⟨39, true, (1539/3125)⟩, ⟨37, true, (67187/200000)⟩, ⟨279, true, (109847/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 49, [65, 10, 17], ⟨146, true, (310983/1000000)⟩⟩, ⟨.polynomial 99, [11, 21, 63], ⟨469, true, (166329/500000)⟩⟩, ⟨.polynomial 51, [18, 64, 63], ⟨689, true, (59029/200000)⟩⟩, ⟨.polynomial 90, [6, 52], ⟨123, true, (184693/1000000)⟩⟩, ⟨.polynomial 55, [30], ⟨134, false, (54327/62500)⟩⟩, ⟨.polynomial 55, [39], ⟨145, false, (36291/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 21, 10, 25, 86, 36, 70], ⟨169, true, (187063/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 16, 88, 13, 87, 37, 71], ⟨179, true, (15337/125000)⟩⟩]
def state63 : List Endpoint := [⟨179, true, (15337/125000)⟩, ⟨169, true, (187063/1000000)⟩, ⟨145, false, (36291/125000)⟩, ⟨134, false, (54327/62500)⟩, ⟨123, true, (184693/1000000)⟩, ⟨689, true, (59029/200000)⟩, ⟨469, true, (166329/500000)⟩, ⟨146, true, (310983/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 71, 21, 89, 41, 75, 46], ⟨478, true, (30851/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [68, 6, 27, 88, 45, 34], ⟨568, true, (129953/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [66, 75, 22, 12, 6, 5], ⟨137, false, (463893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 31, 18, 13, 89, 83, 40], ⟨378, true, (187761/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 9, 33, 34, 44, 79, 78], ⟨456, true, (37473/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 12, 84, 27, 61, 7], ⟨456, false, (5377/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [9, 13, 85, 28, 9], ⟨146, false, (265793/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 32, 85, 86, 87, 43, 6], ⟨468, true, (77413/500000)⟩⟩]
def state64 : List Endpoint := [⟨468, true, (77413/500000)⟩, ⟨146, false, (265793/500000)⟩, ⟨456, false, (5377/20000)⟩, ⟨456, true, (37473/200000)⟩, ⟨378, true, (187761/1000000)⟩, ⟨137, false, (463893/1000000)⟩, ⟨568, true, (129953/500000)⟩, ⟨478, true, (30851/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨468, true, (77413/500000)⟩, ⟨146, false, (265793/500000)⟩, ⟨456, false, (5377/20000)⟩, ⟨456, true, (37473/200000)⟩, ⟨378, true, (187761/1000000)⟩, ⟨568, true, (129953/500000)⟩, ⟨179, true, (15337/125000)⟩, ⟨169, true, (187063/1000000)⟩, ⟨689, true, (59029/200000)⟩, ⟨469, true, (166329/500000)⟩, ⟨137, true, (147009/500000)⟩, ⟨125, true, (244221/500000)⟩, ⟨247, true, (59193/200000)⟩, ⟨239, true, (464279/1000000)⟩, ⟨56, true, (294579/1000000)⟩, ⟨39, true, (1539/3125)⟩, ⟨279, true, (109847/500000)⟩, ⟨467, true, (21993/200000)⟩, ⟨346, true, (122323/500000)⟩, ⟨356, true, (179133/1000000)⟩, ⟨167, true, (54009/500000)⟩, ⟨69, true, (66281/250000)⟩, ⟨268, true, (17913/125000)⟩, ⟨149, true, (13093/100000)⟩, ⟨569, true, (318379/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51602916373/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 6, 8, 9, 13, 14, 16, 17, 18, 19, 20, 21, 23, 26, 30, 31, 33, 34, 38, 40, 43, 64, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 20, 17, 39, 40, 38, 24], ⟨579, true, (132429/1000000)⟩⟩, ⟨.polynomial 59, [47, 21], ⟨124, true, (176967/250000)⟩⟩, ⟨.polynomial 60, [46, 19], ⟨134, true, (141963/200000)⟩⟩, ⟨.polynomial 65, [53, 51, 6], ⟨245, true, (74673/200000)⟩⟩, ⟨.polynomial 67, [52, 26, 9], ⟨258, true, (49621/100000)⟩⟩, ⟨.polynomial 92, [52, 21, 4], ⟨259, true, (445123/1000000)⟩⟩, ⟨.polynomial 69, [51, 49, 13], ⟨139, true, (373063/1000000)⟩⟩, ⟨.polynomial 70, [11, 49, 42], ⟨389, true, (373761/1000000)⟩⟩]
def state65 : List Endpoint := [⟨389, true, (373761/1000000)⟩, ⟨139, true, (373063/1000000)⟩, ⟨259, true, (445123/1000000)⟩, ⟨258, true, (49621/100000)⟩, ⟨245, true, (74673/200000)⟩, ⟨134, true, (141963/200000)⟩, ⟨124, true, (176967/250000)⟩, ⟨579, true, (132429/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 73, [45, 7, 44], ⟨569, true, (318429/1000000)⟩⟩, ⟨.polynomial 93, [5, 32, 7, 49, 40], ⟨145, true, (409/3125)⟩⟩, ⟨.polynomial 74, [65, 58, 24, 60, 12], ⟨26, true, (13407/100000)⟩⟩, ⟨.polynomial 75, [61, 30, 59, 29, 13], ⟨236, true, (4581/31250)⟩⟩, ⟨.polynomial 76, [62, 17, 60, 12, 14], ⟨268, true, (143463/1000000)⟩⟩, ⟨.polynomial 77, [63, 4, 61, 22, 15], ⟨269, true, (112611/500000)⟩⟩, ⟨.polynomial 94, [26, 20, 30, 53, 43], ⟨479, true, (129829/1000000)⟩⟩, ⟨.polynomial 78, [66, 36, 7, 4, 28, 67, 43], ⟨36, true, (33641/250000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (33641/250000)⟩, ⟨479, true, (129829/1000000)⟩, ⟨269, true, (112611/500000)⟩, ⟨268, true, (143463/1000000)⟩, ⟨236, true, (4581/31250)⟩, ⟨26, true, (13407/100000)⟩, ⟨145, true, (409/3125)⟩, ⟨569, true, (318429/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 79, [61, 63, 60, 27, 26, 64, 49], ⟨167, true, (54063/500000)⟩⟩, ⟨.polynomial 80, [52, 65, 25, 64, 53, 12, 47], ⟨678, true, (13653/125000)⟩⟩, ⟨.polynomial 100, [14, 61, 58, 6, 12, 36, 49], ⟨356, true, (44853/250000)⟩⟩, ⟨.polynomial 24, [17, 63, 58, 7, 31, 64, 48], ⟨346, true, (15299/62500)⟩⟩, ⟨.polynomial 81, [34, 62, 57, 35, 74, 63, 46], ⟨67, true, (54347/500000)⟩⟩, ⟨.polynomial 83, [19, 63, 60, 34, 33, 14, 48], ⟨127, true, (267889/1000000)⟩⟩, ⟨.polynomial 83, [20, 64, 61, 35, 34, 15, 51], ⟨349, true, (20081/40000)⟩⟩, ⟨.polynomial 26, [73, 65, 69, 0, 35, 66, 55], ⟨467, true, (27511/250000)⟩⟩]
def state67 : List Endpoint := [⟨467, true, (27511/250000)⟩, ⟨349, true, (20081/40000)⟩, ⟨127, true, (267889/1000000)⟩, ⟨67, true, (54347/500000)⟩, ⟨346, true, (15299/62500)⟩, ⟨356, true, (44853/250000)⟩, ⟨678, true, (13653/125000)⟩, ⟨167, true, (54063/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨467, true, (27511/250000)⟩, ⟨127, true, (267889/1000000)⟩, ⟨67, true, (54347/500000)⟩, ⟨346, true, (15299/62500)⟩, ⟨356, true, (44853/250000)⟩, ⟨678, true, (13653/125000)⟩, ⟨167, true, (54063/500000)⟩, ⟨36, true, (33641/250000)⟩, ⟨479, true, (129829/1000000)⟩, ⟨269, true, (112611/500000)⟩, ⟨268, true, (143463/1000000)⟩, ⟨145, true, (409/3125)⟩, ⟨569, true, (318429/1000000)⟩, ⟨139, true, (373063/1000000)⟩, ⟨259, true, (445123/1000000)⟩, ⟨245, true, (74673/200000)⟩, ⟨134, true, (141963/200000)⟩, ⟨579, true, (132429/1000000)⟩, ⟨146, false, (265793/500000)⟩, ⟨456, false, (5377/20000)⟩, ⟨179, true, (15337/125000)⟩, ⟨345, false, (153/500)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 18, 20, 21, 23, 25, 26, 30, 49, 52, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 78] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 84, [4, 31, 29, 16, 36, 11, 18], ⟨357, true, (35693/200000)⟩⟩, ⟨.polynomial 96, [16, 21, 33, 2, 15, 32, 25], ⟨157, true, (127919/1000000)⟩⟩, ⟨.polynomial 86, [17, 30, 42, 10, 44, 19, 21], ⟨279, true, (219873/1000000)⟩⟩, ⟨.polynomial 35, [10, 5, 39], ⟨37, true, (168129/500000)⟩⟩, ⟨.polynomial 42, [46, 42, 4], ⟨247, true, (74011/250000)⟩⟩, ⟨.polynomial 98, [44, 6, 3], ⟨125, true, (61101/125000)⟩⟩, ⟨.polynomial 46, [43, 42, 12], ⟨137, true, (147063/500000)⟩⟩, ⟨.polynomial 49, [38, 7, 13], ⟨146, true, (31117/100000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (31117/100000)⟩, ⟨137, true, (147063/500000)⟩, ⟨125, true, (61101/125000)⟩, ⟨247, true, (74011/250000)⟩, ⟨37, true, (168129/500000)⟩, ⟨279, true, (219873/1000000)⟩, ⟨157, true, (127919/1000000)⟩, ⟨357, true, (35693/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 99, [8, 16, 36], ⟨469, true, (332873/1000000)⟩⟩, ⟨.polynomial 51, [14, 37, 36], ⟨689, true, (36903/125000)⟩⟩, ⟨.polynomial 55, [21], ⟨134, false, (2716/3125)⟩⟩, ⟨.polynomial 55, [27], ⟨145, false, (58037/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [38, 11, 56, 8, 55, 25, 42], ⟨179, true, (24543/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [35, 3, 22, 23, 28, 46, 45], ⟨456, true, (187433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [3, 6, 51, 17, 35, 2], ⟨456, false, (268803/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [4, 7, 52, 18, 4], ⟨146, false, (66417/125000)⟩⟩]
def state69 : List Endpoint := [⟨146, false, (66417/125000)⟩, ⟨456, false, (268803/1000000)⟩, ⟨456, true, (187433/1000000)⟩, ⟨179, true, (24543/200000)⟩, ⟨145, false, (58037/200000)⟩, ⟨134, false, (2716/3125)⟩, ⟨689, true, (36903/125000)⟩, ⟨469, true, (332873/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 22, 16, 47, 48, 46, 28], ⟨579, true, (16557/125000)⟩⟩, ⟨.polynomial 57, [46, 22], ⟨58, true, (354537/500000)⟩⟩, ⟨.polynomial 58, [20, 46], ⟨89, true, (11071/15625)⟩⟩, ⟨.polynomial 59, [57, 25], ⟨124, true, (88497/125000)⟩⟩, ⟨.polynomial 60, [56, 20], ⟨134, true, (354947/500000)⟩⟩, ⟨.polynomial 65, [63, 61, 7], ⟨245, true, (373433/1000000)⟩⟩, ⟨.polynomial 73, [51, 5, 50], ⟨569, true, (39807/125000)⟩⟩, ⟨.polynomial 75, [65, 27, 63, 26, 8], ⟨236, true, (73381/500000)⟩⟩]
def state70 : List Endpoint := [⟨236, true, (73381/500000)⟩, ⟨569, true, (39807/125000)⟩, ⟨245, true, (373433/1000000)⟩, ⟨134, true, (354947/500000)⟩, ⟨124, true, (88497/125000)⟩, ⟨89, true, (11071/15625)⟩, ⟨58, true, (354537/500000)⟩, ⟨579, true, (16557/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨236, true, (73381/500000)⟩, ⟨569, true, (39807/125000)⟩, ⟨245, true, (373433/1000000)⟩, ⟨134, true, (354947/500000)⟩, ⟨124, true, (88497/125000)⟩, ⟨89, true, (11071/15625)⟩, ⟨58, true, (354537/500000)⟩, ⟨579, true, (16557/125000)⟩, ⟨456, false, (268803/1000000)⟩, ⟨179, true, (24543/200000)⟩, ⟨469, true, (332873/1000000)⟩, ⟨137, true, (147063/500000)⟩, ⟨125, true, (61101/125000)⟩, ⟨247, true, (74011/250000)⟩, ⟨279, true, (219873/1000000)⟩, ⟨127, false, (5507246233/12600200000)⟩, ⟨235, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 15, 17, 18, 19, 21, 47, 49, 52, 55, 58, 59, 60, 61, 63, 64, 65, 66, 68] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 77, [26, 1, 24, 10, 8], ⟨269, true, (45069/200000)⟩⟩, ⟨.polynomial 94, [14, 10, 15, 19, 16], ⟨479, true, (64951/500000)⟩⟩, ⟨.polynomial 79, [24, 25, 23, 14, 13, 26, 18], ⟨167, true, (13523/125000)⟩⟩, ⟨.polynomial 24, [7, 24, 21, 3, 16, 25, 18], ⟨346, true, (12243/50000)⟩⟩, ⟨.polynomial 86, [6, 21, 28, 2, 30, 11, 12], ⟨279, true, (219969/1000000)⟩⟩, ⟨.polynomial 88, [5, 4, 25], ⟨239, true, (465107/1000000)⟩⟩, ⟨.polynomial 43, [29, 1, 13], ⟨259, true, (17817/40000)⟩⟩, ⟨.polynomial 46, [29, 28, 4], ⟨137, true, (36773/125000)⟩⟩]
def state71 : List Endpoint := [⟨137, true, (36773/125000)⟩, ⟨259, true, (17817/40000)⟩, ⟨239, true, (465107/1000000)⟩, ⟨279, true, (219969/1000000)⟩, ⟨346, true, (12243/50000)⟩, ⟨167, true, (13523/125000)⟩, ⟨479, true, (64951/500000)⟩, ⟨269, true, (45069/200000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-354537/500000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-11071/15625),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-465107/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-88497/125000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-17817/40000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-354947/500000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-12243/50000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-36773/125000),[])]
def factor9 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-45069/200000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-219969/1000000),[])]
def factor12 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor16 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation17
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation17
def factor17 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (354537/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((354537/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (11071/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((11071/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (465107/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((465107/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨124, true, (88497/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((88497/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (17817/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((17817/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (354947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((354947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (12243/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((12243/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (36773/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((36773/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (45069/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((45069/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (219969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((219969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation17.terms (by simpa [CoordinateRelation17.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(19757/50000)), ((31/251),(102847/250000)), ((596853/1000000),(220/251)), ((596853/1000000),(220/251)), ((596853/1000000),(220/251)), ((596853/1000000),(220/251)), ((6977/20000),(325137/500000)), ((43301/200000),(511609/1000000)), ((171737/500000),(1023537/2000000)), ((144447/250000),(37931/50000)), ((163501/200000),1), ((31/251),(404523/1000000)), ((31/251),(47631/125000)), ((832049/1000000),1)]

def box0 : Box := [((31/251),(105037/250000)), ((31/251),(102847/250000)), ((147153/250000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((147549/250000),(220/251)), ((344221/1000000),(137531/200000)), ((43301/200000),(134121/250000)), ((84961/250000),(1023537/2000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(408057/1000000)), ((31/251),(43107/100000)), ((832049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(408057/1000000)⟩, ⟨1,0,false,(105037/250000)⟩, ⟨1,13,true,(832049/1000000)⟩, ⟨2,1,false,(102847/250000)⟩, ⟨2,2,true,(147153/250000)⟩, ⟨3,12,false,(433677/1000000)⟩, ⟨4,5,true,(147549/250000)⟩, ⟨5,12,false,(43107/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(105037/250000)), ((31/251),(102847/250000)), ((147153/250000),(220/251)), ((118691/200000),(220/251)), ((588367/1000000),(220/251)), ((147549/250000),(220/251)), ((6977/20000),(65701/100000)), ((43301/200000),(134121/250000)), ((171737/500000),(1023537/2000000)), ((576843/1000000),(383223/500000)), ((163501/200000),1), ((31/251),(408057/1000000)), ((31/251),(51907/125000)), ((832049/1000000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(118691/200000)⟩, ⟨7,6,false,(672727/1000000)⟩, ⟨8,9,true,(576843/1000000)⟩, ⟨9,6,false,(65701/100000)⟩, ⟨10,6,true,(6977/20000)⟩, ⟨11,8,true,(171737/500000)⟩, ⟨11,12,false,(51907/125000)⟩, ⟨12,9,false,(383223/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(396087/1000000)), ((31/251),(102847/250000)), ((118691/200000),(220/251)), ((119153/200000),(220/251)), ((118691/200000),(220/251)), ((118691/200000),(220/251)), ((6977/20000),(65701/100000)), ((43301/200000),(103887/200000)), ((171737/500000),(1023537/2000000)), ((576843/1000000),(383223/500000)), ((163501/200000),1), ((31/251),(405617/1000000)), ((31/251),(95963/250000)), ((832049/1000000),1)]
def cutGroup2 : List Cut := [⟨13,12,false,(95963/250000)⟩, ⟨14,5,true,(118691/200000)⟩, ⟨15,7,false,(103887/200000)⟩, ⟨16,4,true,(118691/200000)⟩, ⟨17,2,true,(118691/200000)⟩, ⟨0,11,false,(405617/1000000)⟩, ⟨1,0,false,(396087/1000000)⟩, ⟨6,3,true,(119153/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(396087/1000000)), ((31/251),(102847/250000)), ((119153/200000),(220/251)), ((119153/200000),(220/251)), ((119153/200000),(220/251)), ((119153/200000),(220/251)), ((6977/20000),(20379/31250)), ((43301/200000),(256577/500000)), ((171737/500000),(1023537/2000000)), ((2887/5000),(152033/200000)), ((163501/200000),1), ((31/251),(405617/1000000)), ((31/251),(381703/1000000)), ((832049/1000000),1)]
def cutGroup3 : List Cut := [⟨8,9,true,(2887/5000)⟩, ⟨9,6,false,(20379/31250)⟩, ⟨12,9,false,(152033/200000)⟩, ⟨13,12,false,(381703/1000000)⟩, ⟨14,5,true,(119153/200000)⟩, ⟨15,7,false,(256577/500000)⟩, ⟨16,4,true,(119153/200000)⟩, ⟨17,2,true,(119153/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(19757/50000)), ((31/251),(102847/250000)), ((119153/200000),(220/251)), ((596853/1000000),(220/251)), ((119153/200000),(220/251)), ((596853/1000000),(220/251)), ((6977/20000),(325137/500000)), ((43301/200000),(256577/500000)), ((171737/500000),(1023537/2000000)), ((144447/250000),(37931/50000)), ((163501/200000),1), ((31/251),(404523/1000000)), ((31/251),(47631/125000)), ((832049/1000000),1)]
def cutGroup4 : List Cut := [⟨0,11,false,(404523/1000000)⟩, ⟨1,0,false,(19757/50000)⟩, ⟨6,3,true,(596853/1000000)⟩, ⟨8,9,true,(144447/250000)⟩, ⟨9,6,false,(325137/500000)⟩, ⟨12,9,false,(37931/50000)⟩, ⟨13,12,false,(47631/125000)⟩, ⟨14,5,true,(596853/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨15,7,false,(511609/1000000)⟩, ⟨16,4,true,(596853/1000000)⟩, ⟨17,2,true,(596853/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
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
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((4700708161/251000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7647947597/31250000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-12460813780959/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-289027458809/2000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-170325840483/125500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-1046559679/6300100000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-429879864697/12550000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2795023592859/15687500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((15771716188527/251000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-388086616389/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-16877012573/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((3383192967813/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-3824064295983/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-207853685133/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((149087833594141/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((149293972295869/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((18222147515993/31375000000000))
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

def seeds : List Endpoint := [⟨179, false, (427165231179/2000000000000)⟩, ⟨389, false, (149251316295869/251000000000000)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (149087833594141/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (149087833594141/251000000000000)⟩, ⟨39, false, (6420616811/7875125000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (35175151533/100000000000)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨24, false, (1861049757071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨589, true, (25701382797/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (22139068329/200000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (3103669811/31500500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (427165231179/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((427165231179/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (149251316295869/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((149251316295869/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (224513663394311/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((224513663394311/502000000000000))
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (51536886807/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((51536886807/63001000000))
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
    cap_seed hs (2,1,7) false (2734267879/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((2734267879/6300100000))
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
    cap_seed hs (2,5,8) false (51536886807/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((51536886807/63001000000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (149087833594141/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((149087833594141/251000000000000))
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
    cap_seed hs (0,7,9) true (12362544071/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 true
              [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12])] ((12362544071/31500500000))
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
    cap_seed hs (0,4,5) true (149087833594141/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((149087833594141/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6420616811/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6420616811/7875125000))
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
    cap_seed hs (0,2,7) true (35175151533/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((35175151533/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1867345857071/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1867345857071/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1861049757071/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1861049757071/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (25701382797/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-25701382797/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (567432875829/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-567432875829/2000000000000))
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (22139068329/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-22139068329/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (3103669811/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-3103669811/31500500000))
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,2,3,4,7⟩
def clause : Clause := [[(1,[236, 467]), (-1,[246, 367]), (-1,[267, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 9 0 5 6 8
def clause : Clause := [[(-1,[56, 189]), (-1,[568, 19]), (-1,[68, 159]), (1,[58, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 5 6 8
def clause : Clause := [[(-1,[56, 789]), (1,[568, 79]), (-1,[68, 579]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (1,[467, 235]), (-1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by
      have h := p.upper_area.1
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C53.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C54.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C54.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C55.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 44], ⟨467, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [82, 75, 61], ⟨25, true, (284527/1000000)⟩⟩, ⟨.polynomial 2, [55, 44, 38], ⟨349, true, (117429/250000)⟩⟩, ⟨.polynomial 3, [88, 76, 1, 82, 24], ⟨28, true, (51913/500000)⟩⟩, ⟨.polynomial 4, [84, 75, 83, 79, 22], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [90, 70, 88, 74, 29], ⟨123, true, (25233/200000)⟩⟩, ⟨.polynomial 6, [90, 65, 89, 68, 18], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [62, 53, 59, 58, 13], ⟨358, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (2259/20000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨123, true, (25233/200000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (51913/500000)⟩, ⟨349, true, (117429/250000)⟩, ⟨25, true, (284527/1000000)⟩, ⟨467, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 52, 61, 56, 10], ⟨346, true, (203309/1000000)⟩⟩, ⟨.polynomial 9, [60, 53, 59, 57, 11], ⟨356, true, (3273/20000)⟩⟩, ⟨.polynomial 10, [4, 47, 75, 57, 16], ⟨127, true, (29287/125000)⟩⟩, ⟨.polynomial 11, [65, 46, 56, 51, 15], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [76, 56, 70, 3, 11], ⟨236, true, (9961/100000)⟩⟩, ⟨.polynomial 13, [90, 73, 87, 76, 35], ⟨457, true, (98353/1000000)⟩⟩, ⟨.polynomial 14, [77, 44, 71, 51, 22], ⟨478, true, (11957/100000)⟩⟩, ⟨.polynomial 15, [62, 40, 57, 45, 15], ⟨378, true, (161979/1000000)⟩⟩]
def state1 : List Endpoint := [⟨378, true, (161979/1000000)⟩, ⟨478, true, (11957/100000)⟩, ⟨457, true, (98353/1000000)⟩, ⟨236, true, (9961/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (29287/125000)⟩, ⟨356, true, (3273/20000)⟩, ⟨346, true, (203309/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 57, 86, 84, 23], ⟨38, true, (21337/200000)⟩⟩, ⟨.polynomial 17, [13, 43, 88, 73, 33], ⟨268, true, (21337/200000)⟩⟩, ⟨.polynomial 18, [91, 44, 89, 49, 34], ⟨568, true, (14659/62500)⟩⟩, ⟨.polynomial 19, [12, 48, 91, 75, 35], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 20, [87, 45, 76, 62, 21], ⟨279, true, (152177/1000000)⟩⟩, ⟨.polynomial 21, [58, 106, 68, 105, 74, 104, 27], ⟨27, true, (6439/50000)⟩⟩, ⟨.polynomial 22, [87, 66, 59, 9, 85, 70, 30], ⟨346, true, (114921/500000)⟩⟩, ⟨.polynomial 23, [101, 64, 94, 20, 99, 66, 43], ⟨468, true, (117229/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (117229/1000000)⟩, ⟨346, true, (114921/500000)⟩, ⟨27, true, (6439/50000)⟩, ⟨279, true, (152177/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨568, true, (14659/62500)⟩, ⟨268, true, (21337/200000)⟩, ⟨38, true, (21337/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 67, 85, 21, 88, 73, 38], ⟨456, true, (126931/1000000)⟩⟩, ⟨.polynomial 25, [89, 67, 83, 22, 88, 68, 39], ⟨467, true, (51979/500000)⟩⟩, ⟨.polynomial 26, [101, 55, 7, 98, 97, 61, 44], ⟨169, true, (123563/1000000)⟩⟩, ⟨.polynomial 27, [23, 54, 97, 85, 20, 55, 34], ⟨67, true, (95607/1000000)⟩⟩, ⟨.polynomial 28, [20, 0, 101, 72, 11, 62, 49], ⟨678, true, (24319/250000)⟩⟩, ⟨.polynomial 29, [94, 56, 17, 87, 9, 3, 40], ⟨167, true, (24563/250000)⟩⟩, ⟨.polynomial 30, [105, 55, 101, 62, 103, 57, 47], ⟨568, true, (252609/1000000)⟩⟩, ⟨.polynomial 31, [26, 3, 75], ⟨37, true, (145923/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (145923/500000)⟩, ⟨568, true, (252609/1000000)⟩, ⟨167, true, (24563/250000)⟩, ⟨678, true, (24319/250000)⟩, ⟨67, true, (95607/1000000)⟩, ⟨169, true, (123563/1000000)⟩, ⟨467, true, (51979/500000)⟩, ⟨456, true, (126931/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (145923/500000)⟩, ⟨568, true, (252609/1000000)⟩, ⟨167, true, (24563/250000)⟩, ⟨678, true, (24319/250000)⟩, ⟨67, true, (95607/1000000)⟩, ⟨169, true, (123563/1000000)⟩, ⟨467, true, (51979/500000)⟩, ⟨456, true, (126931/1000000)⟩, ⟨468, true, (117229/1000000)⟩, ⟨346, true, (114921/500000)⟩, ⟨27, true, (6439/50000)⟩, ⟨279, true, (152177/1000000)⟩, ⟨268, true, (21337/200000)⟩, ⟨38, true, (21337/200000)⟩, ⟨378, true, (161979/1000000)⟩, ⟨478, true, (11957/100000)⟩, ⟨457, true, (98353/1000000)⟩, ⟨236, true, (9961/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (29287/125000)⟩, ⟨356, true, (3273/20000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (51913/500000)⟩, ⟨179, false, (427165231179/2000000000000)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (149087833594141/251000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (149087833594141/251000000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨24, false, (1861049757071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 59, 62, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 80, 83, 84, 85, 86, 88, 90, 92, 93, 94, 96, 97, 100, 102, 103, 104, 106, 109, 110, 112, 114, 115, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [76, 75, 16], ⟨45, true, (284353/1000000)⟩⟩, ⟨.polynomial 33, [78, 74, 9], ⟨48, true, (303229/1000000)⟩⟩, ⟨.polynomial 34, [77, 6, 52], ⟨56, true, (281607/1000000)⟩⟩, ⟨.polynomial 35, [20, 70, 23], ⟨235, true, (17813/50000)⟩⟩, ⟨.polynomial 36, [21, 69, 62], ⟨237, true, (28561/100000)⟩⟩, ⟨.polynomial 37, [74, 72, 12], ⟨245, true, (312931/1000000)⟩⟩, ⟨.polynomial 38, [75, 71, 12], ⟨247, true, (144979/500000)⟩⟩, ⟨.polynomial 39, [73, 18, 55], ⟨259, true, (338177/1000000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (338177/1000000)⟩, ⟨247, true, (144979/500000)⟩, ⟨245, true, (312931/1000000)⟩, ⟨237, true, (28561/100000)⟩, ⟨235, true, (17813/50000)⟩, ⟨56, true, (281607/1000000)⟩, ⟨48, true, (303229/1000000)⟩, ⟨45, true, (284353/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [73, 20, 11], ⟨278, true, (296961/1000000)⟩⟩, ⟨.polynomial 41, [37, 18, 68], ⟨146, false, (553653/1000000)⟩⟩, ⟨.polynomial 42, [69, 68, 12], ⟨137, true, (71063/250000)⟩⟩, ⟨.polynomial 43, [70, 68, 16], ⟨139, true, (309563/1000000)⟩⟩, ⟨.polynomial 44, [36, 68, 35], ⟨139, false, (567821/1000000)⟩⟩, ⟨.polynomial 45, [27, 69, 58], ⟨389, true, (347979/1000000)⟩⟩, ⟨.polynomial 46, [66, 20, 16], ⟨146, true, (29521/100000)⟩⟩, ⟨.polynomial 47, [67, 30, 62], ⟨148, true, (30557/100000)⟩⟩]
def state5 : List Endpoint := [⟨148, true, (30557/100000)⟩, ⟨146, true, (29521/100000)⟩, ⟨389, true, (347979/1000000)⟩, ⟨139, false, (567821/1000000)⟩, ⟨139, true, (309563/1000000)⟩, ⟨137, true, (71063/250000)⟩, ⟨146, false, (553653/1000000)⟩, ⟨278, true, (296961/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [19, 62, 61], ⟨689, true, (70819/250000)⟩⟩, ⟨.polynomial 49, [12, 41], ⟨123, true, (80373/500000)⟩⟩, ⟨.polynomial 50, [10, 61], ⟨59, true, (141429/1000000)⟩⟩, ⟨.polynomial 51, [82], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 52, [80], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [65, 90, 98, 100, 64, 62], ⟨56, false, (501669/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [65, 88, 97, 32, 103, 64], ⟨37, false, (147011/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [66, 89, 98, 33, 45, 63], ⟨78, false, (586353/1000000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (586353/1000000)⟩, ⟨37, false, (147011/250000)⟩, ⟨56, false, (501669/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨59, true, (141429/1000000)⟩, ⟨123, true, (80373/500000)⟩, ⟨689, true, (70819/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [67, 90, 99, 34, 102, 20], ⟨357, true, (164111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 45, 22, 46, 99, 13, 76], ⟨169, true, (162579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [68, 1, 101, 26, 24, 87, 80], ⟨478, true, (66181/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 85, 31, 48, 25, 88, 0], ⟨468, true, (66579/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 78, 32, 103, 26, 82, 0], ⟨478, true, (139417/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [69, 30, 102, 26, 107, 42], ⟨36, true, (107913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [70, 31, 103, 27, 11, 102], ⟨69, true, (11899/50000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 34, 104, 35, 112, 26, 102], ⟨236, true, (123549/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (123549/1000000)⟩, ⟨69, true, (11899/50000)⟩, ⟨36, true, (107913/1000000)⟩, ⟨478, true, (139417/1000000)⟩, ⟨468, true, (66579/500000)⟩, ⟨478, true, (66181/500000)⟩, ⟨169, true, (162579/1000000)⟩, ⟨357, true, (164111/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [70, 15, 1, 105, 72, 13], ⟨56, false, (121303/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [71, 16, 2, 106, 55, 97], ⟨268, true, (13399/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [72, 17, 3, 107, 33, 88, 87], ⟨456, true, (154843/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [70, 0, 102, 104, 103, 27], ⟨269, true, (16161/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [70, 88, 55, 29, 104, 54], ⟨479, true, (55501/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 0, 48, 30, 108, 98, 23], ⟨378, true, (177351/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 21, 2, 4, 32, 92, 91], ⟨456, true, (164079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [68, 84, 50, 30, 33, 93, 92], ⟨457, true, (23267/200000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (23267/200000)⟩, ⟨456, true, (164079/1000000)⟩, ⟨378, true, (177351/1000000)⟩, ⟨479, true, (55501/500000)⟩, ⟨269, true, (16161/100000)⟩, ⟨456, true, (154843/1000000)⟩, ⟨268, true, (13399/125000)⟩, ⟨56, false, (121303/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨457, true, (23267/200000)⟩, ⟨456, true, (164079/1000000)⟩, ⟨378, true, (177351/1000000)⟩, ⟨479, true, (55501/500000)⟩, ⟨269, true, (16161/100000)⟩, ⟨268, true, (13399/125000)⟩, ⟨56, false, (121303/250000)⟩, ⟨236, true, (123549/1000000)⟩, ⟨69, true, (11899/50000)⟩, ⟨36, true, (107913/1000000)⟩, ⟨478, true, (139417/1000000)⟩, ⟨169, true, (162579/1000000)⟩, ⟨357, true, (164111/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨59, true, (141429/1000000)⟩, ⟨123, true, (80373/500000)⟩, ⟨689, true, (70819/250000)⟩, ⟨148, true, (30557/100000)⟩, ⟨146, true, (29521/100000)⟩, ⟨139, false, (567821/1000000)⟩, ⟨137, true, (71063/250000)⟩, ⟨146, false, (553653/1000000)⟩, ⟨247, true, (144979/500000)⟩, ⟨56, true, (281607/1000000)⟩, ⟨568, true, (252609/1000000)⟩, ⟨167, true, (24563/250000)⟩, ⟨678, true, (24319/250000)⟩, ⟨67, true, (95607/1000000)⟩, ⟨467, true, (51979/500000)⟩, ⟨346, true, (114921/500000)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 37, 41, 42, 43, 44, 46, 49, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 109, 110, 111, 113, 114, 115, 116, 117, 118, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [35, 19, 61, 30, 13, 14], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [36, 55, 22, 65, 17, 70], ⟨127, true, (60531/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [37, 56, 23, 66, 15, 16], ⟨457, false, (206763/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [38, 57, 24, 67, 65, 60], ⟨157, true, (11369/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [35, 30, 64, 65, 66, 16], ⟨356, true, (89219/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [36, 31, 65, 66, 68, 23, 15], ⟨468, true, (73427/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 32, 35, 60, 61, 59, 57], ⟨579, true, (124243/1000000)⟩⟩, ⟨.polynomial 53, [59, 34], ⟨58, true, (348563/500000)⟩⟩]
def state9 : List Endpoint := [⟨58, true, (348563/500000)⟩, ⟨579, true, (124243/1000000)⟩, ⟨468, true, (73427/500000)⟩, ⟨356, true, (89219/500000)⟩, ⟨157, true, (11369/100000)⟩, ⟨457, false, (206763/1000000)⟩, ⟨127, true, (60531/250000)⟩, ⟨456, false, (273533/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [36, 57], ⟨89, true, (695457/1000000)⟩⟩, ⟨.polynomial 55, [74, 35], ⟨124, true, (349051/500000)⟩⟩, ⟨.polynomial 0, [70, 39], ⟨134, true, (10997/15625)⟩⟩, ⟨.polynomial 56, [20, 19, 70], ⟨39, true, (438893/1000000)⟩⟩, ⟨.polynomial 57, [87, 83, 6], ⟨48, true, (166427/500000)⟩⟩, ⟨.polynomial 58, [20, 17, 72], ⟨239, true, (378159/1000000)⟩⟩, ⟨.polynomial 59, [82, 81, 15], ⟨245, true, (350079/1000000)⟩⟩, ⟨.polynomial 60, [81, 13, 11], ⟨125, true, (224407/500000)⟩⟩]
def state10 : List Endpoint := [⟨125, true, (224407/500000)⟩, ⟨245, true, (350079/1000000)⟩, ⟨239, true, (378159/1000000)⟩, ⟨48, true, (166427/500000)⟩, ⟨39, true, (438893/1000000)⟩, ⟨134, true, (10997/15625)⟩, ⟨124, true, (349051/500000)⟩, ⟨89, true, (695457/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 61, [83, 21, 41], ⟨258, true, (452801/1000000)⟩⟩, ⟨.polynomial 2, [81, 75, 20], ⟨349, true, (243859/500000)⟩⟩, ⟨.polynomial 62, [30, 76, 11], ⟨359, true, (190677/500000)⟩⟩, ⟨.polynomial 63, [80, 78, 30], ⟨139, true, (348579/1000000)⟩⟩, ⟨.polynomial 64, [22, 78, 68], ⟨389, true, (363351/1000000)⟩⟩, ⟨.polynomial 65, [75, 31, 71], ⟨148, true, (325417/1000000)⟩⟩, ⟨.polynomial 66, [51, 25, 71], ⟨469, true, (7699/25000)⟩⟩, ⟨.polynomial 67, [75, 16, 72], ⟨569, true, (310243/1000000)⟩⟩]
def state11 : List Endpoint := [⟨569, true, (310243/1000000)⟩, ⟨469, true, (7699/25000)⟩, ⟨148, true, (325417/1000000)⟩, ⟨389, true, (363351/1000000)⟩, ⟨139, true, (348579/1000000)⟩, ⟨359, true, (190677/500000)⟩, ⟨349, true, (243859/500000)⟩, ⟨258, true, (452801/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [48, 15, 39, 95, 69], ⟨69, true, (14903/62500)⟩⟩, ⟨.polynomial 11, [14, 78, 5, 82, 58], ⟨149, true, (24759/200000)⟩⟩, ⟨.polynomial 69, [101, 93, 50, 94, 25], ⟨26, true, (31841/250000)⟩⟩, ⟨.polynomial 70, [95, 22, 94, 57, 26], ⟨236, true, (138813/1000000)⟩⟩, ⟨.polynomial 71, [96, 53, 95, 22, 27], ⟨268, true, (27163/200000)⟩⟩, ⟨.polynomial 72, [97, 5, 96, 6, 28], ⟨269, true, (105093/500000)⟩⟩, ⟨.polynomial 13, [104, 96, 103, 53, 27], ⟨27, true, (689/4000)⟩⟩, ⟨.polynomial 73, [101, 6, 10, 4, 17, 102, 67], ⟨36, true, (118223/1000000)⟩⟩]
def state12 : List Endpoint := [⟨36, true, (118223/1000000)⟩, ⟨27, true, (689/4000)⟩, ⟨269, true, (105093/500000)⟩, ⟨268, true, (27163/200000)⟩, ⟨236, true, (138813/1000000)⟩, ⟨26, true, (31841/250000)⟩, ⟨149, true, (24759/200000)⟩, ⟨69, true, (14903/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨36, true, (118223/1000000)⟩, ⟨27, true, (689/4000)⟩, ⟨269, true, (105093/500000)⟩, ⟨268, true, (27163/200000)⟩, ⟨236, true, (138813/1000000)⟩, ⟨149, true, (24759/200000)⟩, ⟨569, true, (310243/1000000)⟩, ⟨148, true, (325417/1000000)⟩, ⟨389, true, (363351/1000000)⟩, ⟨139, true, (348579/1000000)⟩, ⟨359, true, (190677/500000)⟩, ⟨349, true, (243859/500000)⟩, ⟨258, true, (452801/1000000)⟩, ⟨125, true, (224407/500000)⟩, ⟨245, true, (350079/1000000)⟩, ⟨48, true, (166427/500000)⟩, ⟨39, true, (438893/1000000)⟩, ⟨134, true, (10997/15625)⟩, ⟨124, true, (349051/500000)⟩, ⟨89, true, (695457/1000000)⟩, ⟨58, true, (348563/500000)⟩, ⟨579, true, (124243/1000000)⟩, ⟨468, true, (73427/500000)⟩, ⟨356, true, (89219/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨457, true, (23267/200000)⟩, ⟨56, false, (121303/250000)⟩, ⟨345, false, (153/500)⟩, ⟨689, true, (70819/250000)⟩, ⟨139, false, (567821/1000000)⟩, ⟨137, true, (71063/250000)⟩, ⟨247, true, (144979/500000)⟩, ⟨56, true, (281607/1000000)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 38, 45, 49, 52, 53, 55, 56, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [62, 67, 61, 13, 30, 68, 44], ⟨167, true, (4081/40000)⟩⟩, ⟨.polynomial 75, [51, 69, 29, 68, 52, 13, 41], ⟨678, true, (102397/1000000)⟩⟩, ⟨.polynomial 22, [20, 63, 57, 6, 33, 64, 41], ⟨346, true, (24147/100000)⟩⟩, ⟨.polynomial 76, [35, 62, 56, 19, 76, 63, 37], ⟨67, true, (100473/1000000)⟩⟩, ⟨.polynomial 25, [73, 63, 70, 15, 35, 64, 47], ⟨467, true, (21507/200000)⟩⟩, ⟨.polynomial 77, [59, 70, 14, 30, 15, 60, 40], ⟨479, true, (116833/1000000)⟩⟩, ⟨.polynomial 30, [38, 56, 77, 27, 26, 57, 52], ⟨568, true, (261371/1000000)⟩⟩, ⟨.polynomial 78, [21, 58, 75, 1, 76, 28, 31], ⟨279, true, (20099/100000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (20099/100000)⟩, ⟨568, true, (261371/1000000)⟩, ⟨479, true, (116833/1000000)⟩, ⟨467, true, (21507/200000)⟩, ⟨67, true, (100473/1000000)⟩, ⟨346, true, (24147/100000)⟩, ⟨678, true, (102397/1000000)⟩, ⟨167, true, (4081/40000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [9, 81, 75], ⟨25, true, (1433/4000)⟩⟩, ⟨.polynomial 31, [9, 5, 70], ⟨37, true, (19481/62500)⟩⟩, ⟨.polynomial 34, [83, 6, 63], ⟨56, true, (286473/1000000)⟩⟩, ⟨.polynomial 35, [15, 79, 34], ⟨235, true, (410251/1000000)⟩⟩, ⟨.polynomial 80, [16, 14, 72], ⟨239, true, (441999/1000000)⟩⟩, ⟨.polynomial 38, [82, 79, 8], ⟨247, true, (58707/200000)⟩⟩, ⟨.polynomial 81, [82, 17, 7], ⟨258, true, (245093/500000)⟩⟩, ⟨.polynomial 39, [82, 7, 36], ⟨259, true, (418233/1000000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (418233/1000000)⟩, ⟨258, true, (245093/500000)⟩, ⟨247, true, (58707/200000)⟩, ⟨239, true, (441999/1000000)⟩, ⟨235, true, (410251/1000000)⟩, ⟨56, true, (286473/1000000)⟩, ⟨37, true, (19481/62500)⟩, ⟨25, true, (1433/4000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [53, 13, 78], ⟨146, false, (21681/40000)⟩⟩, ⟨.polynomial 42, [79, 78, 16], ⟨137, true, (11521/40000)⟩⟩, ⟨.polynomial 46, [73, 13, 17], ⟨146, true, (1891/6250)⟩⟩, ⟨.polynomial 82, [14, 13, 70], ⟨469, true, (39671/125000)⟩⟩, ⟨.polynomial 48, [18, 71, 70], ⟨689, true, (288397/1000000)⟩⟩, ⟨.polynomial 83, [8, 50], ⟨123, true, (39333/200000)⟩⟩, ⟨.polynomial 50, [6, 71], ⟨59, true, (174909/1000000)⟩⟩, ⟨.polynomial 51, [40], ⟨145, false, (4628/15625)⟩⟩]
def state15 : List Endpoint := [⟨145, false, (4628/15625)⟩, ⟨59, true, (174909/1000000)⟩, ⟨123, true, (39333/200000)⟩, ⟨689, true, (288397/1000000)⟩, ⟨469, true, (39671/125000)⟩, ⟨146, true, (1891/6250)⟩, ⟨137, true, (11521/40000)⟩, ⟨146, false, (21681/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 91, 97, 25, 99, 12], ⟨357, true, (172547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 48, 14, 25, 97, 34, 79], ⟨169, true, (176533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 1, 99, 16, 98, 35, 80], ⟨179, true, (60059/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 80, 23, 100, 42, 84, 49], ⟨478, true, (74647/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [75, 21, 99, 17, 5, 47], ⟨69, true, (245861/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [74, 8, 0, 100, 76, 6], ⟨56, false, (476539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 24, 22, 16, 100, 94, 38], ⟨378, true, (183539/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 10, 33, 34, 45, 88, 87], ⟨456, true, (177587/1000000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (177587/1000000)⟩, ⟨378, true, (183539/1000000)⟩, ⟨56, false, (476539/1000000)⟩, ⟨69, true, (245861/1000000)⟩, ⟨478, true, (74647/500000)⟩, ⟨179, true, (60059/500000)⟩, ⟨169, true, (176533/1000000)⟩, ⟨357, true, (172547/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨456, true, (177587/1000000)⟩, ⟨378, true, (183539/1000000)⟩, ⟨56, false, (476539/1000000)⟩, ⟨69, true, (245861/1000000)⟩, ⟨478, true, (74647/500000)⟩, ⟨179, true, (60059/500000)⟩, ⟨169, true, (176533/1000000)⟩, ⟨357, true, (172547/1000000)⟩, ⟨145, false, (4628/15625)⟩, ⟨59, true, (174909/1000000)⟩, ⟨123, true, (39333/200000)⟩, ⟨689, true, (288397/1000000)⟩, ⟨469, true, (39671/125000)⟩, ⟨146, true, (1891/6250)⟩, ⟨137, true, (11521/40000)⟩, ⟨146, false, (21681/40000)⟩, ⟨258, true, (245093/500000)⟩, ⟨247, true, (58707/200000)⟩, ⟨239, true, (441999/1000000)⟩, ⟨56, true, (286473/1000000)⟩, ⟨25, true, (1433/4000)⟩, ⟨279, true, (20099/100000)⟩, ⟨568, true, (261371/1000000)⟩, ⟨467, true, (21507/200000)⟩, ⟨67, true, (100473/1000000)⟩, ⟨346, true, (24147/100000)⟩, ⟨678, true, (102397/1000000)⟩, ⟨167, true, (4081/40000)⟩, ⟨36, true, (118223/1000000)⟩, ⟨149, true, (24759/200000)⟩, ⟨569, true, (310243/1000000)⟩, ⟨148, true, (325417/1000000)⟩, ⟨124, true, (349051/500000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 37, 38, 39, 50, 59, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [38, 13, 62, 25, 33, 8], ⟨456, false, (27083/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [39, 56, 15, 66, 11, 33], ⟨127, true, (25027/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [40, 57, 16, 67, 65, 60], ⟨157, true, (114221/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 0, 17, 10, 79, 23, 78], ⟨27, true, (180163/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [38, 31, 65, 66, 67, 11], ⟨356, true, (5631/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [39, 32, 66, 67, 69, 36, 9], ⟨468, true, (30607/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [21, 33, 29, 61, 62, 60, 36], ⟨579, true, (65137/500000)⟩⟩, ⟨.polynomial 53, [60, 33], ⟨58, true, (702247/1000000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (702247/1000000)⟩, ⟨579, true, (65137/500000)⟩, ⟨468, true, (30607/200000)⟩, ⟨356, true, (5631/31250)⟩, ⟨27, true, (180163/1000000)⟩, ⟨157, true, (114221/1000000)⟩, ⟨127, true, (25027/100000)⟩, ⟨456, false, (27083/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [32, 59], ⟨89, true, (700323/1000000)⟩⟩, ⟨.polynomial 55, [75, 36], ⟨124, true, (1123/1600)⟩⟩, ⟨.polynomial 0, [71, 33], ⟨134, true, (141477/200000)⟩⟩, ⟨.polynomial 1, [7, 84, 78], ⟨25, true, (366163/1000000)⟩⟩, ⟨.polynomial 56, [40, 15, 72], ⟨39, true, (114271/250000)⟩⟩, ⟨.polynomial 57, [87, 84, 7], ⟨48, true, (67807/200000)⟩⟩, ⟨.polynomial 59, [83, 82, 14], ⟨245, true, (363587/1000000)⟩⟩, ⟨.polynomial 60, [82, 13, 12], ⟨125, true, (457491/1000000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (457491/1000000)⟩, ⟨245, true, (363587/1000000)⟩, ⟨48, true, (67807/200000)⟩, ⟨39, true, (114271/250000)⟩, ⟨25, true, (366163/1000000)⟩, ⟨134, true, (141477/200000)⟩, ⟨124, true, (1123/1600)⟩, ⟨89, true, (700323/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 84, [83, 37, 9], ⟨259, true, (53033/125000)⟩⟩, ⟨.polynomial 63, [79, 77, 23], ⟨139, true, (362533/1000000)⟩⟩, ⟨.polynomial 64, [19, 77, 68], ⟨389, true, (369539/1000000)⟩⟩, ⟨.polynomial 65, [74, 23, 71], ⟨148, true, (167647/500000)⟩⟩, ⟨.polynomial 67, [73, 13, 71], ⟨569, true, (158137/500000)⟩⟩, ⟨.polynomial 68, [40, 12, 30, 92, 68], ⟨69, true, (247451/1000000)⟩⟩, ⟨.polynomial 85, [7, 51, 12, 78, 65], ⟨145, true, (1966/15625)⟩⟩, ⟨.polynomial 11, [12, 77, 5, 0, 59], ⟨149, true, (127099/1000000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (127099/1000000)⟩, ⟨145, true, (1966/15625)⟩, ⟨69, true, (247451/1000000)⟩, ⟨569, true, (158137/500000)⟩, ⟨148, true, (167647/500000)⟩, ⟨389, true, (369539/1000000)⟩, ⟨139, true, (362533/1000000)⟩, ⟨259, true, (53033/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 69, [98, 92, 43, 93, 23], ⟨26, true, (65153/500000)⟩⟩, ⟨.polynomial 70, [94, 20, 93, 50, 24], ⟨236, true, (72397/500000)⟩⟩, ⟨.polynomial 71, [95, 48, 94, 20, 25], ⟨268, true, (71151/500000)⟩⟩, ⟨.polynomial 72, [96, 6, 95, 39, 26], ⟨269, true, (43517/200000)⟩⟩, ⟨.polynomial 86, [45, 33, 49, 83, 68], ⟨479, true, (124309/1000000)⟩⟩, ⟨.polynomial 73, [99, 7, 10, 4, 47, 100, 68], ⟨36, true, (32023/250000)⟩⟩, ⟨.polynomial 87, [101, 13, 41, 18, 21, 98, 72], ⟨69, true, (256941/1000000)⟩⟩, ⟨.polynomial 88, [56, 98, 92, 16, 96, 99, 75], ⟨467, true, (10977/100000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (10977/100000)⟩, ⟨69, true, (256941/1000000)⟩, ⟨36, true, (32023/250000)⟩, ⟨479, true, (124309/1000000)⟩, ⟨269, true, (43517/200000)⟩, ⟨268, true, (71151/500000)⟩, ⟨236, true, (72397/500000)⟩, ⟨26, true, (65153/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨467, true, (10977/100000)⟩, ⟨69, true, (256941/1000000)⟩, ⟨36, true, (32023/250000)⟩, ⟨479, true, (124309/1000000)⟩, ⟨269, true, (43517/200000)⟩, ⟨268, true, (71151/500000)⟩, ⟨236, true, (72397/500000)⟩, ⟨149, true, (127099/1000000)⟩, ⟨145, true, (1966/15625)⟩, ⟨569, true, (158137/500000)⟩, ⟨148, true, (167647/500000)⟩, ⟨389, true, (369539/1000000)⟩, ⟨139, true, (362533/1000000)⟩, ⟨259, true, (53033/125000)⟩, ⟨125, true, (457491/1000000)⟩, ⟨245, true, (363587/1000000)⟩, ⟨48, true, (67807/200000)⟩, ⟨39, true, (114271/250000)⟩, ⟨25, true, (366163/1000000)⟩, ⟨134, true, (141477/200000)⟩, ⟨124, true, (1123/1600)⟩, ⟨58, true, (702247/1000000)⟩, ⟨579, true, (65137/500000)⟩, ⟨468, true, (30607/200000)⟩, ⟨356, true, (5631/31250)⟩, ⟨456, false, (27083/100000)⟩, ⟨56, false, (476539/1000000)⟩, ⟨179, true, (60059/500000)⟩, ⟨689, true, (288397/1000000)⟩, ⟨137, true, (11521/40000)⟩, ⟨146, false, (21681/40000)⟩, ⟨258, true, (245093/500000)⟩, ⟨247, true, (58707/200000)⟩, ⟨239, true, (441999/1000000)⟩, ⟨56, true, (286473/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 31, 34, 37, 43, 46, 47, 48, 49, 50, 51, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 74, [62, 67, 61, 14, 29, 68, 45], ⟨167, true, (103563/1000000)⟩⟩, ⟨.polynomial 75, [52, 69, 29, 68, 53, 32, 43], ⟨678, true, (107647/1000000)⟩⟩, ⟨.polynomial 22, [22, 63, 58, 8, 34, 64, 43], ⟨346, true, (244327/1000000)⟩⟩, ⟨.polynomial 76, [37, 62, 57, 20, 76, 63, 40], ⟨67, true, (103321/1000000)⟩⟩, ⟨.polynomial 89, [24, 63, 60, 37, 36, 16, 43], ⟨127, true, (260131/1000000)⟩⟩, ⟨.polynomial 90, [29, 61, 59, 24, 66, 13, 35], ⟨357, true, (86939/500000)⟩⟩, ⟨.polynomial 91, [21, 33, 63, 1, 19, 62, 50], ⟨157, true, (30611/250000)⟩⟩, ⟨.polynomial 30, [41, 58, 78, 29, 28, 59, 54], ⟨568, true, (265167/1000000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (265167/1000000)⟩, ⟨157, true, (30611/250000)⟩, ⟨357, true, (86939/500000)⟩, ⟨127, true, (260131/1000000)⟩, ⟨67, true, (103321/1000000)⟩, ⟨346, true, (244327/1000000)⟩, ⟨678, true, (107647/1000000)⟩, ⟨167, true, (103563/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 78, [23, 60, 76, 11, 77, 30, 33], ⟨279, true, (13267/62500)⟩⟩, ⟨.polynomial 31, [11, 5, 70], ⟨37, true, (324413/1000000)⟩⟩, ⟨.polynomial 92, [12, 11, 70], ⟨39, true, (478033/1000000)⟩⟩, ⟨.polynomial 34, [84, 7, 65], ⟨56, true, (289321/1000000)⟩⟩, ⟨.polynomial 80, [18, 16, 72], ⟨239, true, (455379/1000000)⟩⟩, ⟨.polynomial 38, [82, 79, 13], ⟨247, true, (29577/100000)⟩⟩, ⟨.polynomial 93, [81, 9, 7], ⟨125, true, (19023/40000)⟩⟩, ⟨.polynomial 81, [83, 20, 7], ⟨258, true, (500469/1000000)⟩⟩]
def state22 : List Endpoint := [⟨258, true, (500469/1000000)⟩, ⟨125, true, (19023/40000)⟩, ⟨247, true, (29577/100000)⟩, ⟨239, true, (455379/1000000)⟩, ⟨56, true, (289321/1000000)⟩, ⟨39, true, (478033/1000000)⟩, ⟨37, true, (324413/1000000)⟩, ⟨279, true, (13267/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [83, 7, 38], ⟨259, true, (217773/500000)⟩⟩, ⟨.polynomial 42, [79, 78, 16], ⟨137, true, (289563/1000000)⟩⟩, ⟨.polynomial 46, [74, 18, 17], ⟨146, true, (306333/1000000)⟩⟩, ⟨.polynomial 82, [19, 22, 71], ⟨469, true, (327079/1000000)⟩⟩, ⟨.polynomial 48, [18, 72, 71], ⟨689, true, (293647/1000000)⟩⟩, ⟨.polynomial 50, [4, 71], ⟨59, true, (3643/20000)⟩⟩, ⟨.polynomial 51, [30], ⟨134, false, (13659/15625)⟩⟩, ⟨.polynomial 51, [42], ⟨145, false, (58523/200000)⟩⟩]
def state23 : List Endpoint := [⟨145, false, (58523/200000)⟩, ⟨134, false, (13659/15625)⟩, ⟨59, true, (3643/20000)⟩, ⟨689, true, (293647/1000000)⟩, ⟨469, true, (327079/1000000)⟩, ⟨146, true, (306333/1000000)⟩, ⟨137, true, (289563/1000000)⟩, ⟨259, true, (217773/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 48, 12, 26, 96, 36, 79], ⟨169, true, (181969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 19, 98, 15, 97, 37, 80], ⟨179, true, (60799/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 80, 22, 99, 42, 84, 49], ⟨478, true, (152731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [73, 6, 28, 98, 75, 5], ⟨56, false, (470521/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 31, 19, 14, 98, 92, 39], ⟨378, true, (186317/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 8, 33, 34, 44, 87, 86], ⟨456, true, (183653/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 11, 92, 27, 65, 6], ⟨456, false, (53941/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [8, 12, 93, 28, 8], ⟨146, false, (536849/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (536849/1000000)⟩, ⟨456, false, (53941/200000)⟩, ⟨456, true, (183653/1000000)⟩, ⟨378, true, (186317/1000000)⟩, ⟨56, false, (470521/1000000)⟩, ⟨478, true, (152731/1000000)⟩, ⟨179, true, (60799/500000)⟩, ⟨169, true, (181969/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨146, false, (536849/1000000)⟩, ⟨456, false, (53941/200000)⟩, ⟨456, true, (183653/1000000)⟩, ⟨378, true, (186317/1000000)⟩, ⟨56, false, (470521/1000000)⟩, ⟨478, true, (152731/1000000)⟩, ⟨179, true, (60799/500000)⟩, ⟨169, true, (181969/1000000)⟩, ⟨689, true, (293647/1000000)⟩, ⟨469, true, (327079/1000000)⟩, ⟨137, true, (289563/1000000)⟩, ⟨258, true, (500469/1000000)⟩, ⟨125, true, (19023/40000)⟩, ⟨247, true, (29577/100000)⟩, ⟨239, true, (455379/1000000)⟩, ⟨56, true, (289321/1000000)⟩, ⟨39, true, (478033/1000000)⟩, ⟨279, true, (13267/62500)⟩, ⟨568, true, (265167/1000000)⟩, ⟨157, true, (30611/250000)⟩, ⟨357, true, (86939/500000)⟩, ⟨67, true, (103321/1000000)⟩, ⟨346, true, (244327/1000000)⟩, ⟨678, true, (107647/1000000)⟩, ⟨167, true, (103563/1000000)⟩, ⟨467, true, (10977/100000)⟩, ⟨69, true, (256941/1000000)⟩, ⟨149, true, (127099/1000000)⟩, ⟨569, true, (158137/500000)⟩, ⟨148, true, (167647/500000)⟩, ⟨25, true, (366163/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 39, 41, 42, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 19, 10, 20, 72, 30, 71], ⟨27, true, (183243/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [33, 25, 58, 59, 60, 21], ⟨356, true, (45117/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [34, 26, 59, 60, 62, 31, 7], ⟨468, true, (155803/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 27, 28, 55, 56, 54, 31], ⟨579, true, (65839/500000)⟩⟩, ⟨.polynomial 53, [54, 27], ⟨58, true, (707497/1000000)⟩⟩, ⟨.polynomial 54, [26, 53], ⟨89, true, (703171/1000000)⟩⟩, ⟨.polynomial 55, [68, 30], ⟨124, true, (703413/1000000)⟩⟩, ⟨.polynomial 0, [64, 32], ⟨134, true, (35481/50000)⟩⟩]
def state25 : List Endpoint := [⟨134, true, (35481/50000)⟩, ⟨124, true, (703413/1000000)⟩, ⟨89, true, (703171/1000000)⟩, ⟨58, true, (707497/1000000)⟩, ⟨579, true, (65839/500000)⟩, ⟨468, true, (155803/1000000)⟩, ⟨356, true, (45117/250000)⟩, ⟨27, true, (183243/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 1, [7, 77, 71], ⟨25, true, (369243/1000000)⟩⟩, ⟨.polynomial 57, [79, 76, 6], ⟨48, true, (341803/1000000)⟩⟩, ⟨.polynomial 59, [75, 74, 12], ⟨245, true, (369653/1000000)⟩⟩, ⟨.polynomial 84, [74, 28, 7], ⟨259, true, (8739/20000)⟩⟩, ⟨.polynomial 63, [70, 68, 19], ⟨139, true, (367969/1000000)⟩⟩, ⟨.polynomial 64, [16, 68, 60], ⟨389, true, (372317/1000000)⟩⟩, ⟨.polynomial 65, [66, 19, 63], ⟨148, true, (338731/1000000)⟩⟩, ⟨.polynomial 67, [65, 11, 63], ⟨569, true, (158839/500000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (158839/500000)⟩, ⟨148, true, (338731/1000000)⟩, ⟨389, true, (372317/1000000)⟩, ⟨139, true, (367969/1000000)⟩, ⟨259, true, (8739/20000)⟩, ⟨245, true, (369653/1000000)⟩, ⟨48, true, (341803/1000000)⟩, ⟨25, true, (369243/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 85, [5, 43, 9, 69, 56], ⟨145, true, (64119/500000)⟩⟩, ⟨.polynomial 11, [9, 68, 4, 0, 51], ⟨149, true, (12913/100000)⟩⟩, ⟨.polynomial 69, [88, 82, 33, 83, 19], ⟨26, true, (16479/125000)⟩⟩, ⟨.polynomial 70, [84, 17, 83, 41, 20], ⟨236, true, (73239/500000)⟩⟩, ⟨.polynomial 71, [85, 38, 84, 17, 21], ⟨268, true, (145159/1000000)⟩⟩, ⟨.polynomial 72, [86, 5, 85, 30, 22], ⟨269, true, (8893/40000)⟩⟩, ⟨.polynomial 86, [35, 28, 39, 74, 59], ⟨479, true, (64177/500000)⟩⟩, ⟨.polynomial 73, [89, 49, 9, 4, 37, 90, 59], ⟨36, true, (131579/1000000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (131579/1000000)⟩, ⟨479, true, (64177/500000)⟩, ⟨269, true, (8893/40000)⟩, ⟨268, true, (145159/1000000)⟩, ⟨236, true, (73239/500000)⟩, ⟨26, true, (16479/125000)⟩, ⟨149, true, (12913/100000)⟩, ⟨145, true, (64119/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [91, 12, 32, 15, 18, 88, 63], ⟨69, true, (262163/1000000)⟩⟩, ⟨.polynomial 88, [47, 88, 82, 14, 86, 89, 66], ⟨467, true, (13859/125000)⟩⟩, ⟨.polynomial 74, [84, 89, 83, 38, 36, 90, 67], ⟨167, true, (52993/500000)⟩⟩, ⟨.polynomial 75, [74, 91, 35, 90, 75, 38, 65], ⟨678, true, (21913/200000)⟩⟩, ⟨.polynomial 22, [21, 85, 80, 8, 41, 86, 65], ⟨346, true, (30687/125000)⟩⟩, ⟨.polynomial 76, [44, 84, 79, 45, 98, 85, 62], ⟨67, true, (5313/50000)⟩⟩, ⟨.polynomial 89, [23, 85, 82, 44, 43, 17, 65], ⟨127, true, (264783/1000000)⟩⟩, ⟨.polynomial 90, [29, 83, 81, 23, 88, 14, 31], ⟨357, true, (176407/1000000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (176407/1000000)⟩, ⟨127, true, (264783/1000000)⟩, ⟨67, true, (5313/50000)⟩, ⟨346, true, (30687/125000)⟩, ⟨678, true, (21913/200000)⟩, ⟨167, true, (52993/500000)⟩, ⟨467, true, (13859/125000)⟩, ⟨69, true, (262163/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [21, 38, 85, 1, 20, 84, 72], ⟨157, true, (125739/1000000)⟩⟩, ⟨.polynomial 30, [48, 80, 100, 29, 28, 81, 76], ⟨568, true, (267419/1000000)⟩⟩, ⟨.polynomial 78, [23, 82, 98, 11, 99, 30, 35], ⟨279, true, (27141/125000)⟩⟩, ⟨.polynomial 31, [11, 5, 92], ⟨37, true, (330839/1000000)⟩⟩, ⟨.polynomial 92, [12, 11, 92], ⟨39, true, (243371/500000)⟩⟩, ⟨.polynomial 34, [106, 7, 87], ⟨56, true, (14613/50000)⟩⟩, ⟨.polynomial 80, [18, 16, 94], ⟨239, true, (461803/1000000)⟩⟩, ⟨.polynomial 38, [104, 101, 13], ⟨247, true, (37109/125000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (37109/125000)⟩, ⟨239, true, (461803/1000000)⟩, ⟨56, true, (14613/50000)⟩, ⟨39, true, (243371/500000)⟩, ⟨37, true, (330839/1000000)⟩, ⟨279, true, (27141/125000)⟩, ⟨568, true, (267419/1000000)⟩, ⟨157, true, (125739/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨247, true, (37109/125000)⟩, ⟨239, true, (461803/1000000)⟩, ⟨56, true, (14613/50000)⟩, ⟨39, true, (243371/500000)⟩, ⟨37, true, (330839/1000000)⟩, ⟨279, true, (27141/125000)⟩, ⟨568, true, (267419/1000000)⟩, ⟨157, true, (125739/1000000)⟩, ⟨357, true, (176407/1000000)⟩, ⟨127, true, (264783/1000000)⟩, ⟨67, true, (5313/50000)⟩, ⟨346, true, (30687/125000)⟩, ⟨678, true, (21913/200000)⟩, ⟨167, true, (52993/500000)⟩, ⟨467, true, (13859/125000)⟩, ⟨69, true, (262163/1000000)⟩, ⟨36, true, (131579/1000000)⟩, ⟨479, true, (64177/500000)⟩, ⟨269, true, (8893/40000)⟩, ⟨268, true, (145159/1000000)⟩, ⟨149, true, (12913/100000)⟩, ⟨145, true, (64119/500000)⟩, ⟨569, true, (158839/500000)⟩, ⟨148, true, (338731/1000000)⟩, ⟨389, true, (372317/1000000)⟩, ⟨139, true, (367969/1000000)⟩, ⟨245, true, (369653/1000000)⟩, ⟨48, true, (341803/1000000)⟩, ⟨25, true, (369243/1000000)⟩, ⟨134, true, (35481/50000)⟩, ⟨579, true, (65839/500000)⟩, ⟨468, true, (155803/1000000)⟩, ⟨356, true, (45117/250000)⟩, ⟨56, false, (470521/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 36, 37, 38, 44, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 93, [66, 9, 7], ⟨125, true, (241761/500000)⟩⟩, ⟨.polynomial 81, [68, 20, 7], ⟨258, true, (252789/500000)⟩⟩, ⟨.polynomial 39, [68, 7, 32], ⟨259, true, (220903/500000)⟩⟩, ⟨.polynomial 42, [64, 63, 16], ⟨137, true, (145993/500000)⟩⟩, ⟨.polynomial 46, [59, 18, 17], ⟨146, true, (154929/500000)⟩⟩, ⟨.polynomial 82, [19, 22, 56], ⟨469, true, (166113/500000)⟩⟩, ⟨.polynomial 48, [18, 57, 56], ⟨689, true, (59113/200000)⟩⟩, ⟨.polynomial 50, [4, 56], ⟨59, true, (2887/15625)⟩⟩]
def state30 : List Endpoint := [⟨59, true, (2887/15625)⟩, ⟨689, true, (59113/200000)⟩, ⟨469, true, (166113/500000)⟩, ⟨146, true, (154929/500000)⟩, ⟨137, true, (145993/500000)⟩, ⟨259, true, (220903/500000)⟩, ⟨258, true, (252789/500000)⟩, ⟨125, true, (241761/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [29], ⟨134, false, (435881/500000)⟩⟩, ⟨.polynomial 51, [38], ⟨145, false, (14519/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 42, 12, 26, 81, 35, 64], ⟨169, true, (92343/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 19, 83, 15, 82, 36, 65], ⟨179, true, (4887/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [45, 65, 22, 84, 39, 69, 43], ⟨478, true, (154589/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [58, 6, 28, 83, 60, 5], ⟨56, false, (18733/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 31, 19, 14, 83, 77, 38], ⟨378, true, (37521/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 8, 33, 34, 41, 72, 71], ⟨456, true, (18629/100000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (18629/100000)⟩, ⟨378, true, (37521/200000)⟩, ⟨56, false, (18733/40000)⟩, ⟨478, true, (154589/1000000)⟩, ⟨179, true, (4887/40000)⟩, ⟨169, true, (92343/500000)⟩, ⟨145, false, (14519/50000)⟩, ⟨134, false, (435881/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 11, 77, 27, 50, 6], ⟨456, false, (134479/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [8, 12, 78, 28, 8], ⟨146, false, (266633/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [55, 25, 14, 26, 93, 46, 92], ⟨27, true, (2891/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [54, 32, 79, 80, 81, 27], ⟨356, true, (90497/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [55, 33, 80, 81, 83, 43, 7], ⟨468, true, (19613/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 34, 35, 76, 77, 75, 43], ⟨579, true, (132183/1000000)⟩⟩, ⟨.polynomial 53, [75, 34], ⟨58, true, (141883/200000)⟩⟩, ⟨.polynomial 54, [33, 74], ⟨89, true, (70611/100000)⟩⟩]
def state32 : List Endpoint := [⟨89, true, (70611/100000)⟩, ⟨58, true, (141883/200000)⟩, ⟨579, true, (132183/1000000)⟩, ⟨468, true, (19613/125000)⟩, ⟨356, true, (90497/500000)⟩, ⟨27, true, (2891/15625)⟩, ⟨146, false, (266633/500000)⟩, ⟨456, false, (134479/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [89, 37], ⟨124, true, (176459/250000)⟩⟩, ⟨.polynomial 0, [85, 39], ⟨134, true, (355361/500000)⟩⟩, ⟨.polynomial 1, [7, 98, 92], ⟨25, true, (23189/62500)⟩⟩, ⟨.polynomial 57, [100, 97, 6], ⟨48, true, (42863/125000)⟩⟩, ⟨.polynomial 59, [96, 95, 12], ⟨245, true, (37229/100000)⟩⟩, ⟨.polynomial 84, [95, 34, 7], ⟨259, true, (442311/1000000)⟩⟩, ⟨.polynomial 63, [91, 89, 19], ⟨139, true, (185343/500000)⟩⟩, ⟨.polynomial 64, [16, 89, 81], ⟨389, true, (74721/200000)⟩⟩]
def state33 : List Endpoint := [⟨389, true, (74721/200000)⟩, ⟨139, true, (185343/500000)⟩, ⟨259, true, (442311/1000000)⟩, ⟨245, true, (37229/100000)⟩, ⟨48, true, (42863/125000)⟩, ⟨25, true, (23189/62500)⟩, ⟨134, true, (355361/500000)⟩, ⟨124, true, (176459/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨389, true, (74721/200000)⟩, ⟨139, true, (185343/500000)⟩, ⟨259, true, (442311/1000000)⟩, ⟨245, true, (37229/100000)⟩, ⟨48, true, (42863/125000)⟩, ⟨25, true, (23189/62500)⟩, ⟨134, true, (355361/500000)⟩, ⟨124, true, (176459/250000)⟩, ⟨89, true, (70611/100000)⟩, ⟨58, true, (141883/200000)⟩, ⟨579, true, (132183/1000000)⟩, ⟨468, true, (19613/125000)⟩, ⟨356, true, (90497/500000)⟩, ⟨146, false, (266633/500000)⟩, ⟨456, false, (134479/500000)⟩, ⟨56, false, (18733/40000)⟩, ⟨478, true, (154589/1000000)⟩, ⟨179, true, (4887/40000)⟩, ⟨689, true, (59113/200000)⟩, ⟨469, true, (166113/500000)⟩, ⟨137, true, (145993/500000)⟩, ⟨258, true, (252789/500000)⟩, ⟨125, true, (241761/500000)⟩, ⟨247, true, (37109/125000)⟩, ⟨239, true, (461803/1000000)⟩, ⟨56, true, (14613/50000)⟩, ⟨39, true, (243371/500000)⟩, ⟨279, true, (27141/125000)⟩, ⟨568, true, (267419/1000000)⟩, ⟨346, true, (30687/125000)⟩, ⟨69, true, (262163/1000000)⟩, ⟨149, true, (12913/100000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 25, 26, 28, 30, 31, 32, 33, 34, 35, 37, 38, 43, 47, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 65, [53, 16, 50], ⟨148, true, (340589/1000000)⟩⟩, ⟨.polynomial 67, [52, 11, 50], ⟨569, true, (318183/1000000)⟩⟩, ⟨.polynomial 85, [5, 33, 9, 56, 43], ⟨145, true, (6487/50000)⟩⟩, ⟨.polynomial 11, [9, 55, 4, 0, 38], ⟨149, true, (3257/25000)⟩⟩, ⟨.polynomial 69, [75, 69, 29, 70, 18], ⟨26, true, (66607/500000)⟩⟩, ⟨.polynomial 70, [71, 17, 70, 34, 19], ⟨236, true, (147471/1000000)⟩⟩, ⟨.polynomial 71, [72, 34, 71, 17, 20], ⟨268, true, (146721/1000000)⟩⟩, ⟨.polynomial 72, [73, 5, 72, 26, 21], ⟨269, true, (224897/1000000)⟩⟩]
def state34 : List Endpoint := [⟨269, true, (224897/1000000)⟩, ⟨268, true, (146721/1000000)⟩, ⟨236, true, (147471/1000000)⟩, ⟨26, true, (66607/500000)⟩, ⟨149, true, (3257/25000)⟩, ⟨145, true, (6487/50000)⟩, ⟨569, true, (318183/1000000)⟩, ⟨148, true, (340589/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 86, [31, 25, 35, 61, 46], ⟨479, true, (65049/500000)⟩⟩, ⟨.polynomial 73, [76, 39, 9, 4, 33, 77, 46], ⟨36, true, (66799/500000)⟩⟩, ⟨.polynomial 87, [78, 12, 28, 15, 18, 75, 50], ⟨69, true, (33077/125000)⟩⟩, ⟨.polynomial 88, [40, 75, 69, 14, 73, 76, 53], ⟨467, true, (55671/500000)⟩⟩, ⟨.polynomial 74, [71, 76, 70, 34, 32, 77, 54], ⟨167, true, (107267/1000000)⟩⟩, ⟨.polynomial 75, [61, 78, 31, 77, 62, 34, 52], ⟨678, true, (110433/1000000)⟩⟩, ⟨.polynomial 22, [21, 72, 67, 8, 37, 73, 52], ⟨346, true, (3851/15625)⟩⟩, ⟨.polynomial 76, [40, 71, 66, 41, 85, 72, 49], ⟨67, true, (107699/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (107699/1000000)⟩, ⟨346, true, (3851/15625)⟩, ⟨678, true, (110433/1000000)⟩, ⟨167, true, (107267/1000000)⟩, ⟨467, true, (55671/500000)⟩, ⟨69, true, (33077/125000)⟩, ⟨36, true, (66799/500000)⟩, ⟨479, true, (65049/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 89, [23, 72, 69, 40, 39, 17, 52], ⟨127, true, (267271/1000000)⟩⟩, ⟨.polynomial 90, [29, 70, 68, 23, 75, 14, 30], ⟨357, true, (89069/500000)⟩⟩, ⟨.polynomial 91, [21, 35, 72, 1, 20, 71, 59], ⟨157, true, (127183/1000000)⟩⟩, ⟨.polynomial 30, [44, 67, 87, 29, 28, 68, 63], ⟨568, true, (268689/1000000)⟩⟩, ⟨.polynomial 78, [23, 69, 85, 11, 86, 30, 34], ⟨279, true, (219421/1000000)⟩⟩, ⟨.polynomial 31, [11, 5, 79], ⟨37, true, (334297/1000000)⟩⟩, ⟨.polynomial 92, [12, 11, 79], ⟨39, true, (245607/500000)⟩⟩, ⟨.polynomial 34, [93, 7, 74], ⟨56, true, (293699/1000000)⟩⟩]
def state36 : List Endpoint := [⟨56, true, (293699/1000000)⟩, ⟨39, true, (245607/500000)⟩, ⟨37, true, (334297/1000000)⟩, ⟨279, true, (219421/1000000)⟩, ⟨568, true, (268689/1000000)⟩, ⟨157, true, (127183/1000000)⟩, ⟨357, true, (89069/500000)⟩, ⟨127, true, (267271/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 80, [18, 16, 81], ⟨239, true, (58171/125000)⟩⟩, ⟨.polynomial 38, [91, 88, 13], ⟨247, true, (148671/500000)⟩⟩, ⟨.polynomial 93, [90, 9, 7], ⟨125, true, (243727/500000)⟩⟩, ⟨.polynomial 81, [92, 20, 7], ⟨258, true, (50841/100000)⟩⟩, ⟨.polynomial 39, [92, 7, 38], ⟨259, true, (111151/250000)⟩⟩, ⟨.polynomial 42, [88, 87, 16], ⟨137, true, (293267/1000000)⟩⟩, ⟨.polynomial 46, [83, 18, 17], ⟨146, true, (311609/1000000)⟩⟩, ⟨.polynomial 82, [19, 22, 80], ⟨469, true, (8361/25000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (8361/25000)⟩, ⟨146, true, (311609/1000000)⟩, ⟨137, true, (293267/1000000)⟩, ⟨259, true, (111151/250000)⟩, ⟨258, true, (50841/100000)⟩, ⟨125, true, (243727/500000)⟩, ⟨247, true, (148671/500000)⟩, ⟨239, true, (58171/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [18, 81, 80], ⟨689, true, (296433/1000000)⟩⟩, ⟨.polynomial 50, [4, 80], ⟨59, true, (92969/500000)⟩⟩, ⟨.polynomial 51, [31], ⟨134, false, (43513/50000)⟩⟩, ⟨.polynomial 51, [41], ⟨145, false, (144639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [82, 48, 12, 26, 105, 37, 88], ⟨169, true, (2907/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [83, 19, 107, 15, 106, 38, 89], ⟨179, true, (122463/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 89, 22, 108, 42, 93, 49], ⟨478, true, (38829/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [82, 6, 28, 107, 84, 5], ⟨56, false, (467333/1000000)⟩⟩]
def state38 : List Endpoint := [⟨56, false, (467333/1000000)⟩, ⟨478, true, (38829/250000)⟩, ⟨179, true, (122463/1000000)⟩, ⟨169, true, (2907/15625)⟩, ⟨145, false, (144639/500000)⟩, ⟨134, false, (43513/50000)⟩, ⟨59, true, (92969/500000)⟩, ⟨689, true, (296433/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨56, false, (467333/1000000)⟩, ⟨478, true, (38829/250000)⟩, ⟨179, true, (122463/1000000)⟩, ⟨169, true, (2907/15625)⟩, ⟨145, false, (144639/500000)⟩, ⟨134, false, (43513/50000)⟩, ⟨689, true, (296433/1000000)⟩, ⟨469, true, (8361/25000)⟩, ⟨146, true, (311609/1000000)⟩, ⟨137, true, (293267/1000000)⟩, ⟨258, true, (50841/100000)⟩, ⟨125, true, (243727/500000)⟩, ⟨247, true, (148671/500000)⟩, ⟨239, true, (58171/125000)⟩, ⟨56, true, (293699/1000000)⟩, ⟨39, true, (245607/500000)⟩, ⟨279, true, (219421/1000000)⟩, ⟨568, true, (268689/1000000)⟩, ⟨157, true, (127183/1000000)⟩, ⟨357, true, (89069/500000)⟩, ⟨67, true, (107699/1000000)⟩, ⟨346, true, (3851/15625)⟩, ⟨678, true, (110433/1000000)⟩, ⟨167, true, (107267/1000000)⟩, ⟨467, true, (55671/500000)⟩, ⟨69, true, (33077/125000)⟩, ⟨479, true, (65049/500000)⟩, ⟨269, true, (224897/1000000)⟩, ⟨268, true, (146721/1000000)⟩, ⟨149, true, (3257/25000)⟩, ⟨569, true, (318183/1000000)⟩, ⟨148, true, (340589/1000000)⟩, ⟨389, true, (74721/200000)⟩, ⟨245, true, (37229/100000)⟩, ⟨25, true, (23189/62500)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 38, 39, 40, 43, 45, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [44, 26, 16, 12, 70, 64, 32], ⟨378, true, (5881/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [41, 7, 28, 29, 34, 59, 58], ⟨456, true, (2929/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 10, 64, 23, 37, 6], ⟨456, false, (67141/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [8, 11, 65, 24, 8], ⟨146, false, (132699/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [42, 22, 13, 23, 80, 38, 79], ⟨27, true, (23253/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [41, 28, 66, 67, 68, 24], ⟨356, true, (90677/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [42, 29, 67, 68, 70, 37, 7], ⟨468, true, (78721/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 30, 31, 63, 64, 62, 37], ⟨579, true, (132453/1000000)⟩⟩]
def state39 : List Endpoint := [⟨579, true, (132453/1000000)⟩, ⟨468, true, (78721/500000)⟩, ⟨356, true, (90677/500000)⟩, ⟨27, true, (23253/125000)⟩, ⟨146, false, (132699/250000)⟩, ⟨456, false, (67141/250000)⟩, ⟨456, true, (2929/15625)⟩, ⟨378, true, (5881/31250)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [62, 30], ⟨58, true, (710283/1000000)⟩⟩, ⟨.polynomial 54, [29, 61], ⟨89, true, (707549/1000000)⟩⟩, ⟨.polynomial 55, [76, 33], ⟨124, true, (707117/1000000)⟩⟩, ⟨.polynomial 0, [72, 35], ⟨134, true, (88899/125000)⟩⟩, ⟨.polynomial 1, [7, 85, 79], ⟨25, true, (46503/125000)⟩⟩, ⟨.polynomial 57, [87, 84, 6], ⟨48, true, (171721/500000)⟩⟩, ⟨.polynomial 59, [83, 82, 12], ⟨245, true, (23341/62500)⟩⟩, ⟨.polynomial 84, [82, 31, 7], ⟨259, true, (222437/500000)⟩⟩]
def state40 : List Endpoint := [⟨259, true, (222437/500000)⟩, ⟨245, true, (23341/62500)⟩, ⟨48, true, (171721/500000)⟩, ⟨25, true, (46503/125000)⟩, ⟨134, true, (88899/125000)⟩, ⟨124, true, (707117/1000000)⟩, ⟨89, true, (707549/1000000)⟩, ⟨58, true, (710283/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [78, 76, 19], ⟨139, true, (23253/62500)⟩⟩, ⟨.polynomial 64, [16, 76, 68], ⟨389, true, (23387/62500)⟩⟩, ⟨.polynomial 65, [74, 19, 71], ⟨148, true, (85329/250000)⟩⟩, ⟨.polynomial 67, [73, 11, 71], ⟨569, true, (318453/1000000)⟩⟩, ⟨.polynomial 85, [5, 49, 9, 77, 64], ⟨145, true, (130537/1000000)⟩⟩, ⟨.polynomial 11, [9, 76, 4, 0, 59], ⟨149, true, (13087/100000)⟩⟩, ⟨.polynomial 69, [96, 90, 36, 91, 19], ⟨26, true, (33477/250000)⟩⟩, ⟨.polynomial 70, [92, 17, 91, 44, 20], ⟨236, true, (148147/1000000)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (148147/1000000)⟩, ⟨26, true, (33477/250000)⟩, ⟨149, true, (13087/100000)⟩, ⟨145, true, (130537/1000000)⟩, ⟨569, true, (318453/1000000)⟩, ⟨148, true, (85329/250000)⟩, ⟨389, true, (23387/62500)⟩, ⟨139, true, (23253/62500)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 71, [93, 41, 92, 17, 21], ⟨268, true, (147563/1000000)⟩⟩, ⟨.polynomial 72, [94, 5, 93, 32, 22], ⟨269, true, (226087/1000000)⟩⟩, ⟨.polynomial 86, [38, 28, 42, 82, 67], ⟨479, true, (130919/1000000)⟩⟩, ⟨.polynomial 73, [97, 52, 9, 4, 40, 98, 67], ⟨36, true, (67311/500000)⟩⟩, ⟨.polynomial 87, [99, 12, 34, 15, 18, 96, 71], ⟨69, true, (265827/1000000)⟩⟩, ⟨.polynomial 88, [50, 96, 90, 14, 94, 97, 74], ⟨467, true, (55803/500000)⟩⟩, ⟨.polynomial 74, [92, 97, 91, 41, 39, 98, 75], ⟨167, true, (107911/1000000)⟩⟩, ⟨.polynomial 75, [82, 99, 37, 98, 83, 41, 73], ⟨678, true, (11089/100000)⟩⟩]
def state42 : List Endpoint := [⟨678, true, (11089/100000)⟩, ⟨167, true, (107911/1000000)⟩, ⟨467, true, (55803/500000)⟩, ⟨69, true, (265827/1000000)⟩, ⟨36, true, (67311/500000)⟩, ⟨479, true, (130919/1000000)⟩, ⟨269, true, (226087/1000000)⟩, ⟨268, true, (147563/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨678, true, (11089/100000)⟩, ⟨167, true, (107911/1000000)⟩, ⟨467, true, (55803/500000)⟩, ⟨69, true, (265827/1000000)⟩, ⟨36, true, (67311/500000)⟩, ⟨479, true, (130919/1000000)⟩, ⟨269, true, (226087/1000000)⟩, ⟨268, true, (147563/1000000)⟩, ⟨236, true, (148147/1000000)⟩, ⟨149, true, (13087/100000)⟩, ⟨145, true, (130537/1000000)⟩, ⟨569, true, (318453/1000000)⟩, ⟨148, true, (85329/250000)⟩, ⟨389, true, (23387/62500)⟩, ⟨139, true, (23253/62500)⟩, ⟨259, true, (222437/500000)⟩, ⟨245, true, (23341/62500)⟩, ⟨48, true, (171721/500000)⟩, ⟨25, true, (46503/125000)⟩, ⟨134, true, (88899/125000)⟩, ⟨124, true, (707117/1000000)⟩, ⟨58, true, (710283/1000000)⟩, ⟨579, true, (132453/1000000)⟩, ⟨468, true, (78721/500000)⟩, ⟨356, true, (90677/500000)⟩, ⟨146, false, (132699/250000)⟩, ⟨456, false, (67141/250000)⟩, ⟨56, false, (467333/1000000)⟩, ⟨179, true, (122463/1000000)⟩, ⟨247, true, (148671/500000)⟩, ⟨239, true, (58171/125000)⟩, ⟨56, true, (293699/1000000)⟩, ⟨39, true, (245607/500000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 32, 34, 44, 45, 46, 47, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 22, [20, 59, 54, 8, 29, 60, 39], ⟨346, true, (30873/125000)⟩⟩, ⟨.polynomial 76, [32, 58, 53, 33, 72, 59, 36], ⟨67, true, (108429/1000000)⟩⟩, ⟨.polynomial 89, [22, 59, 56, 32, 31, 16, 39], ⟨127, true, (26853/100000)⟩⟩, ⟨.polynomial 90, [27, 57, 55, 22, 62, 13, 28], ⟨357, true, (44813/250000)⟩⟩, ⟨.polynomial 91, [20, 32, 59, 1, 19, 58, 46], ⟨157, true, (63937/500000)⟩⟩, ⟨.polynomial 30, [36, 54, 74, 27, 26, 55, 50], ⟨568, true, (2693/10000)⟩⟩, ⟨.polynomial 78, [22, 56, 72, 11, 73, 28, 32], ⟨279, true, (55131/250000)⟩⟩, ⟨.polynomial 31, [11, 5, 66], ⟨37, true, (336051/1000000)⟩⟩]
def state43 : List Endpoint := [⟨37, true, (336051/1000000)⟩, ⟨279, true, (55131/250000)⟩, ⟨568, true, (2693/10000)⟩, ⟨157, true, (63937/500000)⟩, ⟨357, true, (44813/250000)⟩, ⟨127, true, (26853/100000)⟩, ⟨67, true, (108429/1000000)⟩, ⟨346, true, (30873/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 92, [12, 11, 66], ⟨39, true, (493449/1000000)⟩⟩, ⟨.polynomial 34, [80, 7, 61], ⟨56, true, (294429/1000000)⟩⟩, ⟨.polynomial 80, [18, 16, 68], ⟨239, true, (233617/500000)⟩⟩, ⟨.polynomial 38, [78, 75, 13], ⟨247, true, (148803/500000)⟩⟩, ⟨.polynomial 93, [77, 9, 7], ⟨125, true, (122351/250000)⟩⟩, ⟨.polynomial 81, [79, 20, 7], ⟨258, true, (509863/1000000)⟩⟩, ⟨.polynomial 39, [79, 7, 36], ⟨259, true, (445977/1000000)⟩⟩, ⟨.polynomial 42, [75, 74, 16], ⟨137, true, (293911/1000000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (293911/1000000)⟩, ⟨259, true, (445977/1000000)⟩, ⟨258, true, (509863/1000000)⟩, ⟨125, true, (122351/250000)⟩, ⟨247, true, (148803/500000)⟩, ⟨239, true, (233617/500000)⟩, ⟨56, true, (294429/1000000)⟩, ⟨39, true, (493449/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 46, [70, 18, 17], ⟨146, true, (312517/1000000)⟩⟩, ⟨.polynomial 82, [19, 22, 67], ⟨469, true, (13421/40000)⟩⟩, ⟨.polynomial 48, [18, 68, 67], ⟨689, true, (29689/100000)⟩⟩, ⟨.polynomial 50, [4, 67], ⟨59, true, (11657/62500)⟩⟩, ⟨.polynomial 51, [30], ⟨134, false, (869463/1000000)⟩⟩, ⟨.polynomial 51, [40], ⟨145, false, (36101/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 46, 12, 26, 92, 36, 75], ⟨169, true, (11671/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 19, 94, 15, 93, 37, 76], ⟨179, true, (7663/62500)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (7663/62500)⟩, ⟨169, true, (11671/62500)⟩, ⟨145, false, (36101/125000)⟩, ⟨134, false, (869463/1000000)⟩, ⟨59, true, (11657/62500)⟩, ⟨689, true, (29689/100000)⟩, ⟨469, true, (13421/40000)⟩, ⟨146, true, (312517/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 76, 22, 95, 41, 80, 47], ⟨478, true, (77831/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [69, 6, 28, 94, 71, 5], ⟨56, false, (93363/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 31, 19, 14, 94, 88, 39], ⟨378, true, (47119/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [65, 8, 33, 34, 43, 83, 82], ⟨456, true, (187997/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 11, 88, 27, 61, 6], ⟨456, false, (134193/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [8, 12, 89, 28, 8], ⟨146, false, (529479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [66, 25, 14, 26, 104, 48, 103], ⟨27, true, (186563/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [65, 32, 90, 91, 92, 27], ⟨356, true, (90793/500000)⟩⟩]
def state46 : List Endpoint := [⟨356, true, (90793/500000)⟩, ⟨27, true, (186563/1000000)⟩, ⟨146, false, (529479/1000000)⟩, ⟨456, false, (134193/500000)⟩, ⟨456, true, (187997/1000000)⟩, ⟨378, true, (47119/250000)⟩, ⟨56, false, (93363/200000)⟩, ⟨478, true, (77831/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨356, true, (90793/500000)⟩, ⟨27, true, (186563/1000000)⟩, ⟨146, false, (529479/1000000)⟩, ⟨456, false, (134193/500000)⟩, ⟨456, true, (187997/1000000)⟩, ⟨378, true, (47119/250000)⟩, ⟨56, false, (93363/200000)⟩, ⟨478, true, (77831/500000)⟩, ⟨179, true, (7663/62500)⟩, ⟨169, true, (11671/62500)⟩, ⟨689, true, (29689/100000)⟩, ⟨469, true, (13421/40000)⟩, ⟨137, true, (293911/1000000)⟩, ⟨258, true, (509863/1000000)⟩, ⟨125, true, (122351/250000)⟩, ⟨247, true, (148803/500000)⟩, ⟨239, true, (233617/500000)⟩, ⟨56, true, (294429/1000000)⟩, ⟨39, true, (493449/1000000)⟩, ⟨279, true, (55131/250000)⟩, ⟨568, true, (2693/10000)⟩, ⟨67, true, (108429/1000000)⟩, ⟨346, true, (30873/125000)⟩, ⟨678, true, (11089/100000)⟩, ⟨167, true, (107911/1000000)⟩, ⟨467, true, (55803/500000)⟩, ⟨69, true, (265827/1000000)⟩, ⟨149, true, (13087/100000)⟩, ⟨569, true, (318453/1000000)⟩, ⟨148, true, (85329/250000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 16, 18, 19, 20, 21, 22, 23, 25, 26, 30, 31, 32, 33, 34, 35, 41, 43, 44, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [31, 24, 56, 57, 59, 29, 7], ⟨468, true, (31533/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 25, 26, 52, 53, 51, 29], ⟨579, true, (132599/1000000)⟩⟩, ⟨.polynomial 53, [51, 25], ⟨58, true, (35537/50000)⟩⟩, ⟨.polynomial 54, [24, 50], ⟨89, true, (708279/1000000)⟩⟩, ⟨.polynomial 55, [65, 28], ⟨124, true, (707761/1000000)⟩⟩, ⟨.polynomial 0, [61, 30], ⟨134, true, (22233/31250)⟩⟩, ⟨.polynomial 1, [7, 74, 68], ⟨25, true, (372563/1000000)⟩⟩, ⟨.polynomial 57, [76, 73, 6], ⟨48, true, (68733/200000)⟩⟩]
def state47 : List Endpoint := [⟨48, true, (68733/200000)⟩, ⟨25, true, (372563/1000000)⟩, ⟨134, true, (22233/31250)⟩, ⟨124, true, (707761/1000000)⟩, ⟨89, true, (708279/1000000)⟩, ⟨58, true, (35537/50000)⟩, ⟨579, true, (132599/1000000)⟩, ⟨468, true, (31533/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [72, 71, 12], ⟨245, true, (373997/1000000)⟩⟩, ⟨.polynomial 84, [71, 28, 7], ⟨259, true, (446123/1000000)⟩⟩, ⟨.polynomial 63, [67, 65, 19], ⟨139, true, (5824/15625)⟩⟩, ⟨.polynomial 64, [16, 65, 57], ⟨389, true, (93619/250000)⟩⟩, ⟨.polynomial 65, [63, 19, 60], ⟨148, true, (170831/500000)⟩⟩, ⟨.polynomial 67, [62, 11, 60], ⟨569, true, (318599/1000000)⟩⟩, ⟨.polynomial 85, [5, 41, 9, 66, 53], ⟨145, true, (65469/500000)⟩⟩, ⟨.polynomial 11, [9, 65, 4, 0, 48], ⟨149, true, (131171/1000000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (131171/1000000)⟩, ⟨145, true, (65469/500000)⟩, ⟨569, true, (318599/1000000)⟩, ⟨148, true, (170831/500000)⟩, ⟨389, true, (93619/250000)⟩, ⟨139, true, (5824/15625)⟩, ⟨259, true, (446123/1000000)⟩, ⟨245, true, (373997/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [85, 79, 33, 80, 19], ⟨26, true, (537/4000)⟩⟩, ⟨.polynomial 70, [81, 17, 80, 39, 20], ⟨236, true, (74253/500000)⟩⟩, ⟨.polynomial 71, [82, 38, 81, 17, 21], ⟨268, true, (2959/20000)⟩⟩, ⟨.polynomial 72, [83, 5, 82, 30, 22], ⟨269, true, (28333/125000)⟩⟩, ⟨.polynomial 86, [35, 28, 39, 71, 56], ⟨479, true, (131329/1000000)⟩⟩, ⟨.polynomial 73, [86, 47, 9, 4, 37, 87, 56], ⟨36, true, (67569/500000)⟩⟩, ⟨.polynomial 87, [88, 12, 32, 15, 18, 85, 60], ⟨69, true, (53291/200000)⟩⟩, ⟨.polynomial 88, [45, 85, 79, 14, 83, 86, 63], ⟨467, true, (111737/1000000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (111737/1000000)⟩, ⟨69, true, (53291/200000)⟩, ⟨36, true, (67569/500000)⟩, ⟨479, true, (131329/1000000)⟩, ⟨269, true, (28333/125000)⟩, ⟨268, true, (2959/20000)⟩, ⟨236, true, (74253/500000)⟩, ⟨26, true, (537/4000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 74, [81, 86, 80, 38, 36, 87, 64], ⟨167, true, (108231/1000000)⟩⟩, ⟨.polynomial 75, [71, 88, 35, 87, 72, 38, 62], ⟨678, true, (55563/500000)⟩⟩, ⟨.polynomial 22, [21, 82, 77, 8, 41, 83, 62], ⟨346, true, (30907/125000)⟩⟩, ⟨.polynomial 76, [44, 81, 76, 45, 95, 82, 59], ⟨67, true, (21759/200000)⟩⟩, ⟨.polynomial 89, [23, 82, 79, 44, 43, 17, 62], ⟨127, true, (134593/500000)⟩⟩, ⟨.polynomial 90, [29, 80, 78, 23, 85, 14, 31], ⟨357, true, (11241/62500)⟩⟩, ⟨.polynomial 91, [21, 38, 82, 1, 20, 81, 69], ⟨157, true, (128213/1000000)⟩⟩, ⟨.polynomial 30, [48, 77, 97, 29, 28, 78, 73], ⟨568, true, (16851/62500)⟩⟩]
def state50 : List Endpoint := [⟨568, true, (16851/62500)⟩, ⟨157, true, (128213/1000000)⟩, ⟨357, true, (11241/62500)⟩, ⟨127, true, (134593/500000)⟩, ⟨67, true, (21759/200000)⟩, ⟨346, true, (30907/125000)⟩, ⟨678, true, (55563/500000)⟩, ⟨167, true, (108231/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨568, true, (16851/62500)⟩, ⟨157, true, (128213/1000000)⟩, ⟨357, true, (11241/62500)⟩, ⟨127, true, (134593/500000)⟩, ⟨67, true, (21759/200000)⟩, ⟨346, true, (30907/125000)⟩, ⟨678, true, (55563/500000)⟩, ⟨167, true, (108231/1000000)⟩, ⟨467, true, (111737/1000000)⟩, ⟨69, true, (53291/200000)⟩, ⟨36, true, (67569/500000)⟩, ⟨479, true, (131329/1000000)⟩, ⟨269, true, (28333/125000)⟩, ⟨268, true, (2959/20000)⟩, ⟨236, true, (74253/500000)⟩, ⟨149, true, (131171/1000000)⟩, ⟨145, true, (65469/500000)⟩, ⟨569, true, (318599/1000000)⟩, ⟨148, true, (170831/500000)⟩, ⟨389, true, (93619/250000)⟩, ⟨139, true, (5824/15625)⟩, ⟨245, true, (373997/1000000)⟩, ⟨48, true, (68733/200000)⟩, ⟨25, true, (372563/1000000)⟩, ⟨134, true, (22233/31250)⟩, ⟨579, true, (132599/1000000)⟩, ⟨468, true, (31533/200000)⟩, ⟨356, true, (90793/500000)⟩, ⟨456, false, (134193/500000)⟩, ⟨56, false, (93363/200000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (1867345857071/3137500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 30, 31, 32, 35, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [21, 47, 63, 11, 64, 25, 28], ⟨279, true, (221051/1000000)⟩⟩, ⟨.polynomial 31, [11, 5, 57], ⟨37, true, (336933/1000000)⟩⟩, ⟨.polynomial 92, [12, 11, 57], ⟨39, true, (494593/1000000)⟩⟩, ⟨.polynomial 34, [71, 7, 52], ⟨56, true, (58959/200000)⟩⟩, ⟨.polynomial 80, [18, 16, 59], ⟨239, true, (46817/100000)⟩⟩, ⟨.polynomial 38, [69, 66, 13], ⟨247, true, (297737/1000000)⟩⟩, ⟨.polynomial 93, [68, 9, 7], ⟨125, true, (490399/1000000)⟩⟩, ⟨.polynomial 81, [70, 20, 7], ⟨258, true, (255283/500000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (255283/500000)⟩, ⟨125, true, (490399/1000000)⟩, ⟨247, true, (297737/1000000)⟩, ⟨239, true, (46817/100000)⟩, ⟨56, true, (58959/200000)⟩, ⟨39, true, (494593/1000000)⟩, ⟨37, true, (336933/1000000)⟩, ⟨279, true, (221051/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 39, [70, 7, 33], ⟨259, true, (8933/20000)⟩⟩, ⟨.polynomial 42, [66, 65, 16], ⟨137, true, (294231/1000000)⟩⟩, ⟨.polynomial 46, [61, 18, 17], ⟨146, true, (39121/125000)⟩⟩, ⟨.polynomial 82, [19, 22, 58], ⟨469, true, (168033/500000)⟩⟩, ⟨.polynomial 48, [18, 59, 58], ⟨689, true, (148563/500000)⟩⟩, ⟨.polynomial 50, [4, 58], ⟨59, true, (93397/500000)⟩⟩, ⟨.polynomial 51, [30], ⟨134, false, (434531/500000)⟩⟩, ⟨.polynomial 51, [39], ⟨145, false, (9017/31250)⟩⟩]
def state52 : List Endpoint := [⟨145, false, (9017/31250)⟩, ⟨134, false, (434531/500000)⟩, ⟨59, true, (93397/500000)⟩, ⟨689, true, (148563/500000)⟩, ⟨469, true, (168033/500000)⟩, ⟨146, true, (39121/125000)⟩, ⟨137, true, (294231/1000000)⟩, ⟨259, true, (8933/20000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [60, 43, 12, 26, 83, 36, 66], ⟨169, true, (46771/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 19, 85, 15, 84, 37, 67], ⟨179, true, (122681/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [47, 67, 22, 86, 40, 71, 44], ⟨478, true, (7791/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [60, 6, 28, 85, 62, 5], ⟨56, false, (466549/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [59, 31, 19, 14, 85, 79, 39], ⟨378, true, (94307/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 8, 33, 34, 42, 74, 73], ⟨456, true, (5883/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [7, 11, 79, 27, 52, 6], ⟨456, false, (4192/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [8, 12, 80, 28, 8], ⟨146, false, (264403/500000)⟩⟩]
def state53 : List Endpoint := [⟨146, false, (264403/500000)⟩, ⟨456, false, (4192/15625)⟩, ⟨456, true, (5883/31250)⟩, ⟨378, true, (94307/500000)⟩, ⟨56, false, (466549/1000000)⟩, ⟨478, true, (7791/50000)⟩, ⟨179, true, (122681/1000000)⟩, ⟨169, true, (46771/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [57, 25, 14, 26, 95, 47, 94], ⟨27, true, (93423/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [56, 32, 81, 82, 83, 27], ⟨356, true, (11357/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [57, 33, 82, 83, 85, 44, 7], ⟨468, true, (15777/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 34, 35, 78, 79, 77, 44], ⟨579, true, (5307/40000)⟩⟩, ⟨.polynomial 53, [77, 34], ⟨58, true, (11109/15625)⟩⟩, ⟨.polynomial 54, [33, 76], ⟨89, true, (141729/200000)⟩⟩, ⟨.polynomial 55, [91, 37], ⟨124, true, (708081/1000000)⟩⟩, ⟨.polynomial 0, [87, 39], ⟨134, true, (711587/1000000)⟩⟩]
def state54 : List Endpoint := [⟨134, true, (711587/1000000)⟩, ⟨124, true, (708081/1000000)⟩, ⟨89, true, (141729/200000)⟩, ⟨58, true, (11109/15625)⟩, ⟨579, true, (5307/40000)⟩, ⟨468, true, (15777/100000)⟩, ⟨356, true, (11357/62500)⟩, ⟨27, true, (93423/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨134, true, (711587/1000000)⟩, ⟨124, true, (708081/1000000)⟩, ⟨89, true, (141729/200000)⟩, ⟨58, true, (11109/15625)⟩, ⟨579, true, (5307/40000)⟩, ⟨468, true, (15777/100000)⟩, ⟨356, true, (11357/62500)⟩, ⟨27, true, (93423/500000)⟩, ⟨146, false, (264403/500000)⟩, ⟨456, false, (4192/15625)⟩, ⟨456, true, (5883/31250)⟩, ⟨378, true, (94307/500000)⟩, ⟨56, false, (466549/1000000)⟩, ⟨478, true, (7791/50000)⟩, ⟨179, true, (122681/1000000)⟩, ⟨169, true, (46771/250000)⟩, ⟨689, true, (148563/500000)⟩, ⟨469, true, (168033/500000)⟩, ⟨137, true, (294231/1000000)⟩, ⟨258, true, (255283/500000)⟩, ⟨125, true, (490399/1000000)⟩, ⟨247, true, (297737/1000000)⟩, ⟨239, true, (46817/100000)⟩, ⟨56, true, (58959/200000)⟩, ⟨39, true, (494593/1000000)⟩, ⟨279, true, (221051/1000000)⟩, ⟨568, true, (16851/62500)⟩, ⟨346, true, (30907/125000)⟩, ⟨69, true, (53291/200000)⟩, ⟨149, true, (131171/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (51536886807/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨79, false, (12362544071/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 22, 24, 25, 26, 27, 28, 29, 31, 32, 37, 41, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 1, [7, 65, 59], ⟨25, true, (186423/500000)⟩⟩, ⟨.polynomial 57, [67, 64, 6], ⟨48, true, (34377/100000)⟩⟩, ⟨.polynomial 59, [63, 62, 12], ⟨245, true, (23391/62500)⟩⟩, ⟨.polynomial 84, [62, 28, 7], ⟨259, true, (223363/500000)⟩⟩, ⟨.polynomial 63, [58, 56, 19], ⟨139, true, (93271/250000)⟩⟩, ⟨.polynomial 64, [16, 56, 48], ⟨389, true, (187307/500000)⟩⟩, ⟨.polynomial 65, [54, 19, 51], ⟨148, true, (17091/50000)⟩⟩, ⟨.polynomial 67, [53, 11, 51], ⟨569, true, (12747/40000)⟩⟩]
def state55 : List Endpoint := [⟨569, true, (12747/40000)⟩, ⟨148, true, (17091/50000)⟩, ⟨389, true, (187307/500000)⟩, ⟨139, true, (93271/250000)⟩, ⟨259, true, (223363/500000)⟩, ⟨245, true, (23391/62500)⟩, ⟨48, true, (34377/100000)⟩, ⟨25, true, (186423/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 85, [5, 37, 9, 57, 47], ⟨145, true, (131139/1000000)⟩⟩, ⟨.polynomial 11, [9, 56, 4, 0, 42], ⟨149, true, (65661/500000)⟩⟩, ⟨.polynomial 69, [76, 70, 33, 71, 19], ⟨26, true, (67213/500000)⟩⟩, ⟨.polynomial 70, [72, 17, 71, 38, 20], ⟨236, true, (74349/500000)⟩⟩, ⟨.polynomial 71, [73, 38, 72, 17, 21], ⟨268, true, (2963/20000)⟩⟩, ⟨.polynomial 72, [74, 5, 73, 30, 22], ⟨269, true, (226961/1000000)⟩⟩, ⟨.polynomial 86, [35, 28, 39, 62, 50], ⟨479, true, (131529/1000000)⟩⟩, ⟨.polynomial 73, [77, 43, 9, 4, 37, 78, 50], ⟨36, true, (677/5000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (677/5000)⟩, ⟨479, true, (131529/1000000)⟩, ⟨269, true, (226961/1000000)⟩, ⟨268, true, (2963/20000)⟩, ⟨236, true, (74349/500000)⟩, ⟨26, true, (67213/500000)⟩, ⟨149, true, (65661/500000)⟩, ⟨145, true, (131139/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 87, [79, 12, 32, 15, 18, 76, 54], ⟨69, true, (33347/125000)⟩⟩, ⟨.polynomial 88, [44, 76, 70, 14, 74, 77, 57], ⟨467, true, (55901/500000)⟩⟩, ⟨.polynomial 74, [72, 77, 71, 38, 36, 78, 58], ⟨167, true, (54197/500000)⟩⟩, ⟨.polynomial 75, [62, 79, 35, 78, 63, 38, 56], ⟨678, true, (55621/500000)⟩⟩, ⟨.polynomial 22, [21, 73, 68, 8, 41, 74, 56], ⟨346, true, (123697/500000)⟩⟩, ⟨.polynomial 76, [44, 72, 67, 45, 86, 73, 53], ⟨67, true, (108981/1000000)⟩⟩, ⟨.polynomial 89, [23, 73, 70, 44, 43, 17, 56], ⟨127, true, (53903/200000)⟩⟩, ⟨.polynomial 90, [29, 71, 69, 23, 76, 14, 31], ⟨357, true, (36033/200000)⟩⟩]
def state57 : List Endpoint := [⟨357, true, (36033/200000)⟩, ⟨127, true, (53903/200000)⟩, ⟨67, true, (108981/1000000)⟩, ⟨346, true, (123697/500000)⟩, ⟨678, true, (55621/500000)⟩, ⟨167, true, (54197/500000)⟩, ⟨467, true, (55901/500000)⟩, ⟨69, true, (33347/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 91, [21, 38, 73, 1, 20, 72, 63], ⟨157, true, (6419/50000)⟩⟩, ⟨.polynomial 30, [48, 68, 88, 29, 28, 69, 66], ⟨568, true, (269777/1000000)⟩⟩, ⟨.polynomial 78, [23, 70, 86, 11, 87, 30, 35], ⟨279, true, (221317/1000000)⟩⟩, ⟨.polynomial 31, [11, 5, 80], ⟨37, true, (337381/1000000)⟩⟩, ⟨.polynomial 92, [12, 11, 80], ⟨39, true, (61897/125000)⟩⟩, ⟨.polynomial 34, [94, 7, 75], ⟨56, true, (294981/1000000)⟩⟩, ⟨.polynomial 80, [18, 16, 82], ⟨239, true, (468659/1000000)⟩⟩, ⟨.polynomial 38, [92, 89, 13], ⟨247, true, (148901/500000)⟩⟩]
def state58 : List Endpoint := [⟨247, true, (148901/500000)⟩, ⟨239, true, (468659/1000000)⟩, ⟨56, true, (294981/1000000)⟩, ⟨39, true, (61897/125000)⟩, ⟨37, true, (337381/1000000)⟩, ⟨279, true, (221317/1000000)⟩, ⟨568, true, (269777/1000000)⟩, ⟨157, true, (6419/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨247, true, (148901/500000)⟩, ⟨239, true, (468659/1000000)⟩, ⟨56, true, (294981/1000000)⟩, ⟨39, true, (61897/125000)⟩, ⟨37, true, (337381/1000000)⟩, ⟨279, true, (221317/1000000)⟩, ⟨568, true, (269777/1000000)⟩, ⟨157, true, (6419/50000)⟩, ⟨357, true, (36033/200000)⟩, ⟨127, true, (53903/200000)⟩, ⟨67, true, (108981/1000000)⟩, ⟨346, true, (123697/500000)⟩, ⟨678, true, (55621/500000)⟩, ⟨167, true, (54197/500000)⟩, ⟨467, true, (55901/500000)⟩, ⟨69, true, (33347/125000)⟩, ⟨36, true, (677/5000)⟩, ⟨479, true, (131529/1000000)⟩, ⟨269, true, (226961/1000000)⟩, ⟨268, true, (2963/20000)⟩, ⟨149, true, (65661/500000)⟩, ⟨145, true, (131139/1000000)⟩, ⟨569, true, (12747/40000)⟩, ⟨148, true, (17091/50000)⟩, ⟨389, true, (187307/500000)⟩, ⟨139, true, (93271/250000)⟩, ⟨245, true, (23391/62500)⟩, ⟨48, true, (34377/100000)⟩, ⟨134, true, (711587/1000000)⟩, ⟨468, true, (15777/100000)⟩, ⟨356, true, (11357/62500)⟩, ⟨56, false, (466549/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 29, 30, 32, 37, 38, 44, 62, 63, 64, 66, 67, 68, 69, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 93, [57, 9, 7], ⟨125, true, (98179/200000)⟩⟩, ⟨.polynomial 81, [59, 20, 7], ⟨258, true, (510927/1000000)⟩⟩, ⟨.polynomial 42, [54, 53, 15], ⟨137, true, (147197/500000)⟩⟩, ⟨.polynomial 46, [49, 17, 16], ⟨146, true, (78299/250000)⟩⟩, ⟨.polynomial 82, [18, 21, 47], ⟨469, true, (336331/1000000)⟩⟩, ⟨.polynomial 48, [17, 48, 47], ⟨689, true, (148621/500000)⟩⟩, ⟨.polynomial 51, [27], ⟨134, false, (868861/1000000)⟩⟩, ⟨.polynomial 51, [35], ⟨145, false, (288413/1000000)⟩⟩]
def state59 : List Endpoint := [⟨145, false, (288413/1000000)⟩, ⟨134, false, (868861/1000000)⟩, ⟨689, true, (148621/500000)⟩, ⟨469, true, (336331/1000000)⟩, ⟨146, true, (78299/250000)⟩, ⟨137, true, (147197/500000)⟩, ⟨258, true, (510927/1000000)⟩, ⟨125, true, (98179/200000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 38, 10, 24, 70, 33, 53], ⟨169, true, (187261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 17, 72, 13, 71, 34, 54], ⟨179, true, (61359/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [41, 54, 20, 73, 37, 58, 39], ⟨478, true, (77949/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [50, 28, 16, 11, 71, 65, 35], ⟨378, true, (94341/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [48, 6, 30, 31, 38, 60, 59], ⟨456, true, (188381/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 9, 65, 24, 45, 5], ⟨456, false, (3353/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [7, 10, 66, 25, 7], ⟨146, false, (528467/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [48, 28, 66, 67, 68, 23], ⟨356, true, (11361/62500)⟩⟩]
def state60 : List Endpoint := [⟨356, true, (11361/62500)⟩, ⟨146, false, (528467/1000000)⟩, ⟨456, false, (3353/12500)⟩, ⟨456, true, (188381/1000000)⟩, ⟨378, true, (94341/500000)⟩, ⟨478, true, (77949/500000)⟩, ⟨179, true, (61359/500000)⟩, ⟨169, true, (187261/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [49, 29, 67, 68, 70, 39, 5], ⟨468, true, (157819/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 30, 31, 63, 64, 62, 39], ⟨579, true, (66357/500000)⟩⟩, ⟨.polynomial 55, [74, 31], ⟨124, true, (177061/250000)⟩⟩, ⟨.polynomial 0, [70, 33], ⟨134, true, (177913/250000)⟩⟩, ⟨.polynomial 59, [79, 78, 7], ⟨245, true, (374381/1000000)⟩⟩, ⟨.polynomial 84, [78, 26, 3], ⟨259, true, (447031/1000000)⟩⟩, ⟨.polynomial 63, [74, 72, 13], ⟨139, true, (373261/1000000)⟩⟩, ⟨.polynomial 64, [11, 72, 65], ⟨389, true, (187341/500000)⟩⟩]
def state61 : List Endpoint := [⟨389, true, (187341/500000)⟩, ⟨139, true, (373261/1000000)⟩, ⟨259, true, (447031/1000000)⟩, ⟨245, true, (374381/1000000)⟩, ⟨134, true, (177913/250000)⟩, ⟨124, true, (177061/250000)⟩, ⟨579, true, (66357/500000)⟩, ⟨468, true, (157819/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 67, [68, 6, 67], ⟨569, true, (159357/500000)⟩⟩, ⟨.polynomial 85, [4, 45, 6, 72, 64], ⟨145, true, (3281/25000)⟩⟩, ⟨.polynomial 69, [90, 84, 28, 85, 12], ⟨26, true, (67257/500000)⟩⟩, ⟨.polynomial 70, [86, 11, 85, 38, 13], ⟨236, true, (29759/200000)⟩⟩, ⟨.polynomial 71, [87, 34, 86, 11, 14], ⟨268, true, (148249/1000000)⟩⟩, ⟨.polynomial 72, [88, 4, 87, 24, 15], ⟨269, true, (227107/1000000)⟩⟩, ⟨.polynomial 86, [30, 20, 35, 76, 67], ⟨479, true, (13163/100000)⟩⟩, ⟨.polynomial 73, [91, 46, 7, 4, 32, 92, 67], ⟨36, true, (67767/500000)⟩⟩]
def state62 : List Endpoint := [⟨36, true, (67767/500000)⟩, ⟨479, true, (13163/100000)⟩, ⟨269, true, (227107/1000000)⟩, ⟨268, true, (148249/1000000)⟩, ⟨236, true, (29759/200000)⟩, ⟨26, true, (67257/500000)⟩, ⟨145, true, (3281/25000)⟩, ⟨569, true, (159357/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨36, true, (67767/500000)⟩, ⟨479, true, (13163/100000)⟩, ⟨269, true, (227107/1000000)⟩, ⟨268, true, (148249/1000000)⟩, ⟨236, true, (29759/200000)⟩, ⟨145, true, (3281/25000)⟩, ⟨569, true, (159357/500000)⟩, ⟨139, true, (373261/1000000)⟩, ⟨259, true, (447031/1000000)⟩, ⟨245, true, (374381/1000000)⟩, ⟨134, true, (177913/250000)⟩, ⟨124, true, (177061/250000)⟩, ⟨579, true, (66357/500000)⟩, ⟨356, true, (11361/62500)⟩, ⟨146, false, (528467/1000000)⟩, ⟨456, false, (3353/12500)⟩, ⟨179, true, (61359/500000)⟩, ⟨689, true, (148621/500000)⟩, ⟨137, true, (147197/500000)⟩, ⟨258, true, (510927/1000000)⟩, ⟨125, true, (98179/200000)⟩, ⟨247, true, (148901/500000)⟩, ⟨239, true, (468659/1000000)⟩, ⟨56, true, (294981/1000000)⟩, ⟨39, true, (61897/125000)⟩, ⟨346, true, (123697/500000)⟩, ⟨345, false, (153/500)⟩, ⟨137, false, (224513663394311/502000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (51536886807/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨347, true, (567432875829/2000000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 26, 29, 30, 31, 32, 33, 34, 35, 43, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 94, 95] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 88, [25, 50, 45, 9, 48, 51, 34], ⟨467, true, (22367/200000)⟩⟩, ⟨.polynomial 74, [47, 51, 46, 21, 19, 52, 35], ⟨167, true, (4339/40000)⟩⟩, ⟨.polynomial 75, [38, 53, 19, 52, 39, 21, 34], ⟨678, true, (111301/1000000)⟩⟩, ⟨.polynomial 22, [14, 48, 43, 7, 24, 49, 34], ⟨346, true, (247463/1000000)⟩⟩, ⟨.polynomial 76, [27, 47, 42, 28, 58, 48, 32], ⟨67, true, (27269/250000)⟩⟩, ⟨.polynomial 89, [16, 48, 45, 27, 26, 12, 34], ⟨127, true, (269683/1000000)⟩⟩, ⟨.polynomial 90, [19, 46, 44, 16, 51, 11, 20], ⟨357, true, (180321/1000000)⟩⟩, ⟨.polynomial 91, [16, 23, 48, 1, 15, 47, 40], ⟨157, true, (128463/1000000)⟩⟩]
def state63 : List Endpoint := [⟨157, true, (128463/1000000)⟩, ⟨357, true, (180321/1000000)⟩, ⟨127, true, (269683/1000000)⟩, ⟨67, true, (27269/250000)⟩, ⟨346, true, (247463/1000000)⟩, ⟨678, true, (111301/1000000)⟩, ⟨167, true, (4339/40000)⟩, ⟨467, true, (22367/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 78, [17, 45, 59, 9, 60, 20, 23], ⟨279, true, (27681/125000)⟩⟩, ⟨.polynomial 31, [9, 4, 54], ⟨37, true, (33761/100000)⟩⟩, ⟨.polynomial 38, [62, 59, 9], ⟨247, true, (59567/200000)⟩⟩, ⟨.polynomial 93, [61, 5, 3], ⟨125, true, (245573/500000)⟩⟩, ⟨.polynomial 42, [58, 57, 10], ⟨137, true, (11779/40000)⟩⟩, ⟨.polynomial 46, [53, 12, 11], ⟨146, true, (31331/100000)⟩⟩, ⟨.polynomial 82, [13, 15, 51], ⟨469, true, (67293/200000)⟩⟩, ⟨.polynomial 48, [12, 52, 51], ⟨689, true, (297301/1000000)⟩⟩]
def state64 : List Endpoint := [⟨689, true, (297301/1000000)⟩, ⟨469, true, (67293/200000)⟩, ⟨146, true, (31331/100000)⟩, ⟨137, true, (11779/40000)⟩, ⟨125, true, (245573/500000)⟩, ⟨247, true, (59567/200000)⟩, ⟨37, true, (33761/100000)⟩, ⟨279, true, (27681/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 51, [21], ⟨134, false, (21719/25000)⟩⟩, ⟨.polynomial 51, [27], ⟨145, false, (72087/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [53, 11, 72, 8, 71, 25, 57], ⟨179, true, (7671/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [49, 3, 21, 22, 28, 61, 60], ⟨456, true, (94221/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [3, 6, 66, 16, 46, 2], ⟨456, false, (53643/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [4, 7, 67, 17, 4], ⟨146, false, (528297/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [49, 20, 67, 68, 69, 15], ⟨356, true, (11363/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [1, 21, 22, 63, 64, 62, 29], ⟨579, true, (66367/500000)⟩⟩]
def state65 : List Endpoint := [⟨579, true, (66367/500000)⟩, ⟨356, true, (11363/62500)⟩, ⟨146, false, (528297/1000000)⟩, ⟨456, false, (53643/200000)⟩, ⟨456, true, (94221/500000)⟩, ⟨179, true, (7671/62500)⟩, ⟨145, false, (72087/250000)⟩, ⟨134, false, (21719/25000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨579, true, (66367/500000)⟩, ⟨356, true, (11363/62500)⟩, ⟨456, false, (53643/200000)⟩, ⟨456, true, (94221/500000)⟩, ⟨179, true, (7671/62500)⟩, ⟨469, true, (67293/200000)⟩, ⟨137, true, (11779/40000)⟩, ⟨125, true, (245573/500000)⟩, ⟨247, true, (59567/200000)⟩, ⟨279, true, (27681/125000)⟩, ⟨67, true, (27269/250000)⟩, ⟨346, true, (247463/1000000)⟩, ⟨678, true, (111301/1000000)⟩, ⟨467, true, (22367/200000)⟩, ⟨127, false, (2734267879/6300100000)⟩, ⟨235, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 3, 4, 5, 9, 11, 12, 13, 15, 19, 20, 21, 23, 55, 58, 61, 62, 64, 67, 68, 69, 70, 74, 75, 76, 78] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 53, [17, 12], ⟨58, true, (711151/1000000)⟩⟩, ⟨.polynomial 54, [11, 17], ⟨89, true, (354463/500000)⟩⟩, ⟨.polynomial 0, [23, 15], ⟨134, true, (142337/200000)⟩⟩, ⟨.polynomial 59, [28, 27, 6], ⟨245, true, (187221/500000)⟩⟩, ⟨.polynomial 67, [21, 4, 20], ⟨569, true, (159367/500000)⟩⟩, ⟨.polynomial 70, [30, 6, 29, 16, 7], ⟨236, true, (37211/250000)⟩⟩, ⟨.polynomial 72, [31, 1, 30, 11, 8], ⟨269, true, (227181/1000000)⟩⟩, ⟨.polynomial 86, [15, 11, 16, 25, 21], ⟨479, true, (823/6250)⟩⟩]
def state66 : List Endpoint := [⟨479, true, (823/6250)⟩, ⟨269, true, (227181/1000000)⟩, ⟨236, true, (37211/250000)⟩, ⟨569, true, (159367/500000)⟩, ⟨245, true, (187221/500000)⟩, ⟨134, true, (142337/200000)⟩, ⟨89, true, (354463/500000)⟩, ⟨58, true, (711151/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 74, [30, 31, 29, 15, 14, 32, 23], ⟨167, true, (27129/250000)⟩⟩, ⟨.polynomial 78, [5, 25, 33, 1, 34, 9, 11], ⟨279, true, (110757/500000)⟩⟩, ⟨.polynomial 80, [4, 3, 30], ⟨239, true, (18761/40000)⟩⟩, ⟨.polynomial 42, [33, 32, 2], ⟨137, true, (73629/250000)⟩⟩]
def state67 : List Endpoint := [⟨137, true, (73629/250000)⟩, ⟨239, true, (18761/40000)⟩, ⟨279, true, (110757/500000)⟩, ⟨167, true, (27129/250000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-711151/1000000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-354463/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-18761/40000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-142337/200000),[])]
def factor4 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-73629/250000),[])]
def factor5 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-227181/1000000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-110757/500000),[])]
def factor8 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor12 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation13
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation13
def factor13 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (711151/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((711151/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (354463/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((354463/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (18761/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((18761/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (142337/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((142337/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (73629/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((73629/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (227181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((227181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (110757/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((110757/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation13.terms (by simpa [CoordinateRelation13.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation13.terms) hs (by decide +kernel) hr
    unfold factor13
    norm_num [CoordinateRelation13.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(24603/62500)), ((31/251),(40747/100000)), ((301357/500000),(220/251)), ((301357/500000),(220/251)), ((301357/500000),(220/251)), ((301357/500000),(220/251)), ((175343/500000),(648931/1000000)), ((43301/200000),(253817/500000)), ((345019/1000000),(1023537/2000000)), ((9054/15625),(150929/200000)), ((163501/200000),1), ((31/251),(398173/1000000)), ((31/251),(189617/500000)), ((832431/1000000),1)]

def box0 : Box := [((31/251),(78847/200000)), ((31/251),(40747/100000)), ((596853/1000000),(220/251)), ((150091/250000),(220/251)), ((596853/1000000),(220/251)), ((596853/1000000),(220/251)), ((175343/500000),(649813/1000000)), ((43301/200000),(511609/1000000)), ((171737/500000),(1023537/2000000)), ((144633/250000),(37931/50000)), ((163501/200000),1), ((31/251),(400531/1000000)), ((31/251),(47631/125000)), ((832431/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(400531/1000000)⟩, ⟨1,0,false,(78847/200000)⟩, ⟨1,13,true,(832431/1000000)⟩, ⟨2,1,false,(40747/100000)⟩, ⟨3,3,true,(150091/250000)⟩, ⟨4,9,true,(144633/250000)⟩, ⟨5,6,false,(649813/1000000)⟩, ⟨6,6,true,(175343/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(78847/200000)), ((31/251),(40747/100000)), ((150091/250000),(220/251)), ((150091/250000),(220/251)), ((150091/250000),(220/251)), ((150091/250000),(220/251)), ((175343/500000),(649813/1000000)), ((43301/200000),(510817/1000000)), ((345019/1000000),(1023537/2000000)), ((144633/250000),(189457/250000)), ((163501/200000),1), ((31/251),(398911/1000000)), ((31/251),(190337/500000)), ((832431/1000000),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(345019/1000000)⟩, ⟨8,9,false,(189457/250000)⟩, ⟨9,12,false,(190337/500000)⟩, ⟨10,5,true,(150091/250000)⟩, ⟨11,7,false,(510817/1000000)⟩, ⟨12,4,true,(150091/250000)⟩, ⟨13,2,true,(150091/250000)⟩, ⟨0,11,false,(398911/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(49259/125000)), ((31/251),(40747/100000)), ((150091/250000),(220/251)), ((300989/500000),(220/251)), ((150091/250000),(220/251)), ((300989/500000),(220/251)), ((175343/500000),(81197/125000)), ((43301/200000),(508667/1000000)), ((345019/1000000),(1023537/2000000)), ((579157/1000000),(377839/500000)), ((163501/200000),1), ((31/251),(398911/1000000)), ((31/251),(189851/500000)), ((832431/1000000),1)]
def cutGroup2 : List Cut := [⟨1,0,false,(49259/125000)⟩, ⟨3,3,true,(300989/500000)⟩, ⟨4,9,true,(579157/1000000)⟩, ⟨5,6,false,(81197/125000)⟩, ⟨8,9,false,(377839/500000)⟩, ⟨9,12,false,(189851/500000)⟩, ⟨10,5,true,(300989/500000)⟩, ⟨11,7,false,(508667/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(24603/62500)), ((31/251),(40747/100000)), ((300989/500000),(220/251)), ((301357/500000),(220/251)), ((300989/500000),(220/251)), ((300989/500000),(220/251)), ((175343/500000),(648931/1000000)), ((43301/200000),(508667/1000000)), ((345019/1000000),(1023537/2000000)), ((9054/15625),(150929/200000)), ((163501/200000),1), ((31/251),(398173/1000000)), ((31/251),(189851/500000)), ((832431/1000000),1)]
def cutGroup3 : List Cut := [⟨12,4,true,(300989/500000)⟩, ⟨13,2,true,(300989/500000)⟩, ⟨0,11,false,(398173/1000000)⟩, ⟨1,0,false,(24603/62500)⟩, ⟨3,3,true,(301357/500000)⟩, ⟨4,9,true,(9054/15625)⟩, ⟨5,6,false,(648931/1000000)⟩, ⟨8,9,false,(150929/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨9,12,false,(189617/500000)⟩, ⟨10,5,true,(301357/500000)⟩, ⟨11,7,false,(253817/500000)⟩, ⟨12,4,true,(301357/500000)⟩, ⟨13,2,true,(301357/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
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
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  exact coordinate_bounds p hbox hs hstate67


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((135053203921/7843750000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-15487820139/62500000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2583685415281/25100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-59833286631/400000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1316049784009/251000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-8446163/50400800))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-193011247597/5020000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-17783056647/98046875000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((7398952821269/125500000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-392136788639/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-139668948753/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((10547792106279/502000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8188481081003/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-214867006467/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht14 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((36876207096301/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((73819507411011/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((36193474977519/62750000000000))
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

def seeds : List Endpoint := [⟨179, false, (212138684663/1000000000000)⟩, ⟨389, false, (73805758911011/125500000000000)⟩, ⟨137, false, (110845779966959/251000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,7,9) true (212138684663/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((212138684663/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (73805758911011/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((73805758911011/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (110845779966959/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((110845779966959/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

def clauses : List Clause := [C0.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [2, 6, 0], ⟨139, false, (140189/250000)⟩⟩]
def state0 : List Endpoint := [⟨139, false, (140189/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def factor0 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor1 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation2
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation2
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), (2,[6, 9]), (-1,[6]), (-1,[4, 9]), (-2,[7, 8]), (1,[4, 7]), (1,[8]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), ((-10137/20000),[])]
namespace CoordinateRelation3
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation3
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), (2,[6, 9]), (-1,[2, 9]), (-2,[7, 8]), (1,[2, 7]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), ((-10137/20000),[])]
namespace CoordinateRelation4
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation4
def factor4 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation5
def terms : SignedPoly := [((-279/500),[]), (1,[(3,8,9)]), (1,[(3,9,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation5
def factor5 : Polynomial := [(1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), (1,[5, 12]), (-1,[2, 5]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), (1,[5, 6]), (-1,[5, 8]), ((-279/500),[])]
namespace CoordinateRelation6
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
end CoordinateRelation6
def factor6 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[10]), (1,[]), (-1,[2, 11]), (1,[2, 3])]
namespace CoordinateRelation7
def terms : SignedPoly := [(0,[]), (1,[(4,5,9)]), (-1,[(5,9,1)])]
end CoordinateRelation7
def factor7 : Polynomial := [(-1,[3, 4]), (-1,[13]), (1,[]), (1,[3, 12]), (-1,[5, 12]), (1,[4, 5])]
namespace CoordinateRelation8
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
end CoordinateRelation8
def factor8 : Polynomial := [(1,[2, 5]), (-1,[2, 3]), (-1,[4, 5]), (1,[3, 4])]
namespace CoordinateRelation9
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
end CoordinateRelation9
def factor9 : Polynomial := [(-1,[4, 5]), (1,[2, 5]), (1,[3, 4]), (-1,[2, 3])]
def factor10 : Polynomial := [(1,[5]),(-1,[3])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[10, 13]), (1,[2, 13]), (1,[11, 12]), (-1,[2, 11]), ((73805758911011/125500000000000),[])]
def factor14 : Polynomial := [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5]), ((140189/250000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[0]), ((-31/251),[])]
def factor24 : Polynomial := [(1,[1]), ((-31/251),[])]
def factor25 : Polynomial := [(-1,[3]), ((220/251),[])]
def factor26 : Polynomial := [(-1,[0]), ((24603/62500),[])]
def factor27 : Polynomial := [(1,[4]), ((-301357/500000),[])]
def factor28 : Polynomial := [(1,[6]), ((-175343/500000),[])]
def factor29 : Polynomial := [(1,[9]), ((-9054/15625),[])]
def factor30 : Polynomial := [(-1,[8]), ((1023537/2000000),[])]
def factor31 : Polynomial := [(-1,[10]), (1,[])]
def factor32 : Polynomial := [(-1,[2]), ((220/251),[])]
def factor33 : Polynomial := [(-1,[5]), ((220/251),[])]
def factor34 : Polynomial := [(1,[11]), ((-31/251),[])]
def factor35 : Polynomial := [(-1,[13]), (1,[])]
def factor36 : Polynomial := [(1,[3]), ((-301357/500000),[])]
def factor37 : Polynomial := [(1,[12]), ((-31/251),[])]
def factor38 : Polynomial := [(-1,[4]), ((220/251),[])]
def factor39 : Polynomial := [(-1,[6]), ((648931/1000000),[])]
def factor40 : Polynomial := [(-1,[11]), ((398173/1000000),[])]
def factor41 : Polynomial := [(1,[7]), ((-43301/200000),[])]
def factor42 : Polynomial := [(-1,[9]), ((150929/200000),[])]
def factor43 : Polynomial := [(1,[8]), ((-345019/1000000),[])]
def factor44 : Polynomial := [(1,[10]), ((-163501/200000),[])]
def factor45 : Polynomial := [(1,[13]), ((-832431/1000000),[])]
def factor46 : Polynomial := [(-1,[12]), ((189617/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46], [(101,[23, 24]), (101,[24, 25]), (415,[26, 27]), (101,[26, 28]), (190,[24, 29]), (291,[26, 30]), (124,[26, 31]), (267,[32, 33]), (401,[32, 29]), (93,[32, 34]), (228,[32, 35]), (345,[36, 28]), (446,[36, 30]), (143,[25, 37]), (225,[38, 33]), (391,[33, 28]), (318,[33, 30]), (74,[33, 37]), (59,[28, 34]), (283,[39, 40]), (342,[41, 31]), (54,[39, 35]), (570,[30, 34]), (570,[42, 31]), (54,[43, 35]), (331,[44, 35]), (89,[31, 45]), (446,[40, 46]), (631,[0, 24]), (881,[0, 32]), (54,[0, 37]), (34,[1]), (124,[2]), (244,[3]), (101,[4]), (218,[5]), (124,[6]), (143,[7]), (244,[8]), (124,[9]), (103,[10]), (124,[11]), (1244,[12]), (1,[13]), (1,[14]), (190,[15]), (190,[16]), (631,[17]), (173,[18]), (54,[19]), (282,[20]), (100,[21]), (228,[22])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state0, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [CoordinateRelation3.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation3.terms) hs (by decide +kernel) hr
    unfold factor3
    norm_num [CoordinateRelation3.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation4.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation4.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation5.terms (by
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
      norm_num [CoordinateRelation5.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation6.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [CoordinateRelation6.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.terms) hs (by decide +kernel) hr
    unfold factor6
    norm_num [CoordinateRelation6.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation7.terms (by
      have hcap := p.radial_depth.2
      have hside := (p.square 3).2.2.2
      norm_num [CoordinateRelation7.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation8.terms (by
      have h := p.upper_area.1
      norm_num [CoordinateRelation8.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation8.terms) hs (by decide +kernel) hr
    unfold factor8
    norm_num [CoordinateRelation8.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation9.terms (by
      have h := p.upper_area.2
      norm_num [CoordinateRelation9.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation9.terms) hs (by decide +kernel) hr
    unfold factor9
    norm_num [CoordinateRelation9.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, false, (73805758911011/125500000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,8,9)) ≤ (((73805758911011/125500000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, false, (140189/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,9)) ≤ (((140189/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (24603/62500) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (301357/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (175343/500000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (9054/15625) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (1023537/2000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (301357/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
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
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (648931/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (398173/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (43301/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (150929/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (345019/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (163501/200000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (832431/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (189617/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor46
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
  exact weighted_false p hbox hs hstate0


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(1023537/2000000),true⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmpmmppl
