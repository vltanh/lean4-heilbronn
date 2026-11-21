module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpmpph

/-! The scalar contradiction of the CR/SH route Rppmpmmpmpphh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpphh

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

open UpperSigns.CR_SH (base)

def splitBox : Box := [((12667/100000),(79621/200000)), ((131501/1000000),(306237/1000000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((106619/125000),1), ((144339/500000),(27193/62500)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-2140825521/25000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5961070321/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((59024792017/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-114271612217/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-117869195429/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-175277860799/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((137859917/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((11883932349/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-30311329299/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-180667283307/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-20168598631/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-43939392923/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-187347/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-128839585933/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-41838192113/1004000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,7,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-11891062877/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-578394109/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (2,6,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (3,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb20 := (Bracket.fact (3,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb21 := (Bracket.fact (8,1,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (8,1,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨139, false, (304274215309/500000000000)⟩, ⟨138, false, (17461052019/31250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨347, false, (69141122757/125000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨269, false, (1885650941951/3137500000000)⟩, ⟨259, false, (140523859/251000000)⟩, ⟨258, false, (353650169383/500000000000)⟩, ⟨125, false, (386320140159/500000000000)⟩, ⟨248, false, (59189075349/125000000000)⟩, ⟨237, false, (54390828753/100000000000)⟩, ⟨235, false, (734049/1000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨78, false, (8784084037/15625000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨14, false, (44201/62500)⟩, ⟨35, false, (17311/20000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (102784320453/1000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (5210245049/12500000000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (186867411991/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨128, true, (54178508397/125000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (315543/500000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨237, true, (42823759539/200000000000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (67375542409/500000000000)⟩, ⟨58, true, (23897868513/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (4494095109/20000000000)⟩, ⟨39, true, (111955548869247/251000000000000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨28, true, (16168455481/125000000000)⟩, ⟨27, true, (19496349919/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (65730504713/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((65730504713/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (1663213111/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1663213111/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (68151/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((68151/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (7487034536609/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((7487034536609/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (2437320217/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((2437320217/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (304274215309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((304274215309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (17461052019/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((17461052019/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (140523859/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((140523859/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (79125660428359/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((79125660428359/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (69141122757/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((69141122757/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (416943/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((416943/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (2567144280821/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((2567144280821/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (1885650941951/3137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((1885650941951/3137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (140523859/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((140523859/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (353650169383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((353650169383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (386320140159/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((386320140159/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (59189075349/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((59189075349/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (54390828753/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((54390828753/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (734049/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((734049/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (306056592207/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((306056592207/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (25846885903059/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((25846885903059/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (8784084037/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((8784084037/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (44201/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((44201/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (12272370178047/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((12272370178047/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (765163511/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((765163511/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (68151/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((68151/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (44201/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((44201/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (17311/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((17311/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (102784320453/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-102784320453/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (5210245049/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-5210245049/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (83057/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-83057/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (186867411991/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-186867411991/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (14062501294267/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-14062501294267/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (54178508397/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-54178508397/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (315543/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-315543/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (113679859841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-113679859841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,8) true (55378111113/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 8 false
              [(-1,[2, 11]), (1,[1, 11])] ((-55378111113/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (42823759539/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-42823759539/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (67375542409/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-67375542409/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (23897868513/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-23897868513/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (4494095109/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-4494095109/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (111955548869247/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-111955548869247/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (13738337317/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-13738337317/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (43119/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-43119/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (8548926720507/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-8548926720507/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (16168455481/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-16168455481/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (19496349919/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-19496349919/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (20223390801/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-20223390801/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (6031287763/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-6031287763/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(1,[237, 789]), (-1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 9 0 5 1 7
def clause : Clause := [[(-1,[15, 279]), (-1,[157, 29]), (1,[17, 259]), (-1,[57, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(1,[267, 389]), (-1,[678, 239]), (-1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(1,[467, 389]), (-1,[678, 349]), (-1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,7,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (2,6,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (3,8,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (-1,[456, 239]), (1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,5,6,9⟩
def clause : Clause := [[(-1,[235, 369]), (1,[236, 359]), (-1,[239, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,4,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,6,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C51.terms (by simpa [C51.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C52.terms (by
      have h := p.upper_area.2
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 73, 34], ⟨18, true, (320751/1000000)⟩⟩, ⟨.polynomial 0, [23, 74, 35], ⟨16, false, (8144/15625)⟩⟩, ⟨.polynomial 1, [71, 63, 48], ⟨239, true, (200059/500000)⟩⟩, ⟨.polynomial 2, [57, 51, 40], ⟨359, true, (18049/62500)⟩⟩, ⟨.polynomial 3, [85, 52, 83, 58, 11], ⟨36, true, (23587/125000)⟩⟩, ⟨.polynomial 4, [60, 53, 59, 56, 12], ⟨136, true, (161629/1000000)⟩⟩, ⟨.polynomial 5, [65, 50, 63, 51, 8], ⟨345, true, (29343/200000)⟩⟩, ⟨.polynomial 6, [73, 39, 71, 49, 9], ⟨127, true, (181581/1000000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (181581/1000000)⟩, ⟨345, true, (29343/200000)⟩, ⟨136, true, (161629/1000000)⟩, ⟨36, true, (23587/125000)⟩, ⟨359, true, (18049/62500)⟩, ⟨239, true, (200059/500000)⟩, ⟨16, false, (8144/15625)⟩, ⟨18, true, (320751/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [67, 40, 60, 50, 10], ⟨137, true, (165971/1000000)⟩⟩, ⟨.polynomial 8, [54, 41, 51, 48, 11], ⟨157, true, (19887/200000)⟩⟩, ⟨.polynomial 9, [83, 43, 82, 44, 8], ⟨689, true, (99563/1000000)⟩⟩, ⟨.polynomial 10, [73, 57, 72, 58, 28], ⟨789, true, (95409/1000000)⟩⟩, ⟨.polynomial 11, [95, 1, 85, 72, 32], ⟨268, true, (46989/500000)⟩⟩, ⟨.polynomial 12, [86, 1, 83, 42, 34], ⟨689, true, (130589/1000000)⟩⟩, ⟨.polynomial 13, [96, 2, 84, 75, 25], ⟨79, true, (94767/1000000)⟩⟩, ⟨.polynomial 14, [76, 1, 75, 43, 27], ⟨789, true, (127597/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (127597/1000000)⟩, ⟨79, true, (94767/1000000)⟩, ⟨689, true, (130589/1000000)⟩, ⟨268, true, (46989/500000)⟩, ⟨789, true, (95409/1000000)⟩, ⟨689, true, (99563/1000000)⟩, ⟨157, true, (19887/200000)⟩, ⟨137, true, (165971/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [62, 103, 77, 97, 13, 93, 39], ⟨237, true, (245797/1000000)⟩⟩, ⟨.polynomial 16, [76, 94, 59, 98, 8, 95, 26], ⟨15, true, (150053/500000)⟩⟩, ⟨.polynomial 17, [60, 94, 50, 96, 59, 95, 42], ⟨478, true, (74571/500000)⟩⟩, ⟨.polynomial 18, [100, 84, 73, 107, 14, 86, 38], ⟨56, true, (20423/100000)⟩⟩, ⟨.polynomial 19, [54, 108, 93, 86, 19, 85, 36], ⟨16, true, (224851/1000000)⟩⟩, ⟨.polynomial 20, [3, 82, 11, 103, 98, 84, 34], ⟨17, true, (4451/40000)⟩⟩, ⟨.polynomial 21, [110, 76, 87, 103, 107, 15, 40], ⟨46, true, (130447/1000000)⟩⟩, ⟨.polynomial 22, [52, 102, 94, 71, 96, 69, 26], ⟨67, true, (39851/250000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (39851/250000)⟩, ⟨46, true, (130447/1000000)⟩, ⟨17, true, (4451/40000)⟩, ⟨16, true, (224851/1000000)⟩, ⟨56, true, (20423/100000)⟩, ⟨478, true, (74571/500000)⟩, ⟨15, true, (150053/500000)⟩, ⟨237, true, (245797/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [53, 21, 86, 72, 11, 70, 27], ⟨267, true, (75323/500000)⟩⟩, ⟨.polynomial 24, [54, 81, 6, 73, 65, 71, 28], ⟨467, true, (12001/100000)⟩⟩, ⟨.polynomial 25, [113, 68, 103, 92, 110, 71, 52], ⟨257, true, (132479/1000000)⟩⟩, ⟨.polynomial 26, [81, 59, 77, 66, 80, 61, 33], ⟨567, true, (32823/250000)⟩⟩, ⟨.polynomial 27, [82, 58, 76, 67, 24, 62, 34], ⟨569, true, (163879/1000000)⟩⟩, ⟨.polynomial 28, [6, 102, 69], ⟨48, true, (316447/1000000)⟩⟩, ⟨.polynomial 29, [107, 8, 20], ⟨15, true, (30371/100000)⟩⟩, ⟨.polynomial 30, [108, 16, 67], ⟨59, true, (280767/1000000)⟩⟩]
def state3 : List Endpoint := [⟨59, true, (280767/1000000)⟩, ⟨15, true, (30371/100000)⟩, ⟨48, true, (316447/1000000)⟩, ⟨569, true, (163879/1000000)⟩, ⟨567, true, (32823/250000)⟩, ⟨257, true, (132479/1000000)⟩, ⟨467, true, (12001/100000)⟩, ⟨267, true, (75323/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨59, true, (280767/1000000)⟩, ⟨15, true, (30371/100000)⟩, ⟨48, true, (316447/1000000)⟩, ⟨569, true, (163879/1000000)⟩, ⟨567, true, (32823/250000)⟩, ⟨257, true, (132479/1000000)⟩, ⟨467, true, (12001/100000)⟩, ⟨267, true, (75323/500000)⟩, ⟨67, true, (39851/250000)⟩, ⟨17, true, (4451/40000)⟩, ⟨16, true, (224851/1000000)⟩, ⟨56, true, (20423/100000)⟩, ⟨478, true, (74571/500000)⟩, ⟨237, true, (245797/1000000)⟩, ⟨789, true, (127597/1000000)⟩, ⟨79, true, (94767/1000000)⟩, ⟨689, true, (130589/1000000)⟩, ⟨268, true, (46989/500000)⟩, ⟨157, true, (19887/200000)⟩, ⟨137, true, (165971/1000000)⟩, ⟨127, true, (181581/1000000)⟩, ⟨345, true, (29343/200000)⟩, ⟨136, true, (161629/1000000)⟩, ⟨36, true, (23587/125000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨139, false, (304274215309/500000000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨259, false, (140523859/251000000)⟩, ⟨258, false, (353650169383/500000000000)⟩, ⟨125, false, (386320140159/500000000000)⟩, ⟨248, false, (59189075349/125000000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨78, false, (8784084037/15625000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨14, false, (44201/62500)⟩, ⟨35, false, (17311/20000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (5210245049/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (4494095109/20000000000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨28, true, (16168455481/125000000000)⟩, ⟨27, true, (19496349919/200000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 86, 87, 89, 90, 91, 92, 93, 95, 97, 99, 100, 102, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [10, 76, 51], ⟨18, true, (410851/1000000)⟩⟩, ⟨.polynomial 32, [9, 77, 49], ⟨78, true, (86351/250000)⟩⟩, ⟨.polynomial 33, [10, 17, 49], ⟨69, true, (347171/1000000)⟩⟩, ⟨.polynomial 34, [16, 73, 62], ⟨239, true, (431797/1000000)⟩⟩, ⟨.polynomial 35, [11, 21, 52], ⟨278, true, (42203/125000)⟩⟩, ⟨.polynomial 36, [12, 75, 52], ⟨269, true, (168323/500000)⟩⟩, ⟨.polynomial 37, [73, 69, 12], ⟨347, true, (30601/100000)⟩⟩, ⟨.polynomial 38, [71, 70, 11], ⟨357, true, (79323/250000)⟩⟩]
def state4 : List Endpoint := [⟨357, true, (79323/250000)⟩, ⟨347, true, (30601/100000)⟩, ⟨269, true, (168323/500000)⟩, ⟨278, true, (42203/125000)⟩, ⟨239, true, (431797/1000000)⟩, ⟨69, true, (347171/1000000)⟩, ⟨78, true, (86351/250000)⟩, ⟨18, true, (410851/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [72, 69, 11], ⟨359, true, (349879/1000000)⟩⟩, ⟨.polynomial 40, [31, 71, 60], ⟨138, true, (347629/1000000)⟩⟩, ⟨.polynomial 41, [29, 69, 59], ⟨139, true, (351971/1000000)⟩⟩, ⟨.polynomial 42, [73, 72, 27], ⟨389, true, (316589/1000000)⟩⟩, ⟨.polynomial 43, [67, 18, 64], ⟨146, true, (30601/100000)⟩⟩, ⟨.polynomial 44, [68, 25, 63], ⟨148, true, (167571/500000)⟩⟩, ⟨.polynomial 45, [32, 18, 66], ⟨156, true, (323727/1000000)⟩⟩, ⟨.polynomial 46, [65, 64, 29], ⟨189, true, (313597/1000000)⟩⟩]
def state5 : List Endpoint := [⟨189, true, (313597/1000000)⟩, ⟨156, true, (323727/1000000)⟩, ⟨148, true, (167571/500000)⟩, ⟨146, true, (30601/100000)⟩, ⟨389, true, (316589/1000000)⟩, ⟨139, true, (351971/1000000)⟩, ⟨138, true, (347629/1000000)⟩, ⟨359, true, (349879/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [14, 60], ⟨47, true, (4033/25000)⟩⟩, ⟨.polynomial 48, [11, 51], ⟨256, true, (15241/100000)⟩⟩, ⟨.polynomial 49, [6, 48], ⟨358, true, (143329/1000000)⟩⟩, ⟨.polynomial 50, [10, 46], ⟨589, true, (186649/1000000)⟩⟩, ⟨.polynomial 51, [21], ⟨13, true, (30371/100000)⟩⟩, ⟨.polynomial 52, [42], ⟨135, false, (170657/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 86, 33, 45, 24, 88, 79], ⟨468, true, (7313/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [68, 78, 32, 6, 23, 79, 76], ⟨579, true, (117691/1000000)⟩⟩]
def state6 : List Endpoint := [⟨579, true, (117691/1000000)⟩, ⟨468, true, (7313/62500)⟩, ⟨135, false, (170657/200000)⟩, ⟨13, true, (30371/100000)⟩, ⟨589, true, (186649/1000000)⟩, ⟨358, true, (143329/1000000)⟩, ⟨256, true, (15241/100000)⟩, ⟨47, true, (4033/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 0, 39, 102, 109, 6, 18], ⟨267, true, (75429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [66, 76, 101, 35, 102, 64], ⟨69, false, (594913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [67, 77, 102, 36, 108, 97, 59], ⟨269, false, (138909/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [68, 78, 103, 37, 106, 85, 84], ⟨456, true, (119933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [69, 79, 104, 38, 103, 12], ⟨689, true, (53/400)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 76, 44, 37, 108, 1, 85], ⟨457, true, (117879/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 77, 45, 38, 105, 1], ⟨789, true, (32399/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [71, 79, 107, 39, 106, 0], ⟨689, true, (27249/200000)⟩⟩]
def state7 : List Endpoint := [⟨689, true, (27249/200000)⟩, ⟨789, true, (32399/250000)⟩, ⟨457, true, (117879/1000000)⟩, ⟨689, true, (53/400)⟩, ⟨456, true, (119933/1000000)⟩, ⟨269, false, (138909/250000)⟩, ⟨69, false, (594913/1000000)⟩, ⟨267, true, (75429/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 0, 29, 108, 121, 106, 28], ⟨236, true, (138729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [72, 1, 30, 109, 116, 102], ⟨268, true, (49869/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 101, 106, 1, 39, 26, 4], ⟨567, true, (75197/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 12, 1, 107, 119, 18, 33], ⟨67, true, (159621/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [72, 54, 56, 41, 108, 8, 23], ⟨467, true, (33963/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [10, 84, 107, 12, 110, 9, 93], ⟨457, true, (29999/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [11, 85, 108, 13, 107, 6], ⟨789, true, (69481/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [72, 0, 109, 34, 125, 38, 116], ⟨17, true, (129127/1000000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (129127/1000000)⟩, ⟨789, true, (69481/500000)⟩, ⟨457, true, (29999/250000)⟩, ⟨467, true, (33963/250000)⟩, ⟨67, true, (159621/1000000)⟩, ⟨567, true, (75197/500000)⟩, ⟨268, true, (49869/500000)⟩, ⟨236, true, (138729/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (129127/1000000)⟩, ⟨789, true, (69481/500000)⟩, ⟨457, true, (29999/250000)⟩, ⟨467, true, (33963/250000)⟩, ⟨67, true, (159621/1000000)⟩, ⟨567, true, (75197/500000)⟩, ⟨268, true, (49869/500000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨269, false, (138909/250000)⟩, ⟨267, true, (75429/500000)⟩, ⟨135, false, (170657/200000)⟩, ⟨13, true, (30371/100000)⟩, ⟨589, true, (186649/1000000)⟩, ⟨358, true, (143329/1000000)⟩, ⟨47, true, (4033/25000)⟩, ⟨156, true, (323727/1000000)⟩, ⟨148, true, (167571/500000)⟩, ⟨146, true, (30601/100000)⟩, ⟨139, true, (351971/1000000)⟩, ⟨138, true, (347629/1000000)⟩, ⟨359, true, (349879/1000000)⟩, ⟨357, true, (79323/250000)⟩, ⟨347, true, (30601/100000)⟩, ⟨278, true, (42203/125000)⟩, ⟨239, true, (431797/1000000)⟩, ⟨18, true, (410851/1000000)⟩, ⟨137, true, (165971/1000000)⟩, ⟨345, true, (29343/200000)⟩, ⟨136, true, (161629/1000000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨139, false, (304274215309/500000000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨258, false, (353650169383/500000000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨14, false, (44201/62500)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (5210245049/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (4494095109/20000000000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨28, true, (16168455481/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 12, 13, 15, 18, 19, 20, 21, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 39, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [38, 1, 70, 23, 80, 74], ⟨79, true, (102019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [38, 18, 29, 68, 21, 57, 54], ⟨569, true, (93633/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [39, 57, 28, 24, 67, 60], ⟨157, true, (110461/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 58, 29, 25, 23, 59, 56], ⟨579, true, (7603/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [14, 19, 32, 68, 70, 61, 20], ⟨468, true, (119391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 2, 31, 26, 71, 62, 21], ⟨478, true, (183039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [41, 4, 67, 70, 91, 89, 86], ⟨26, true, (118327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [42, 5, 68, 71, 72, 25], ⟨136, true, (139/800)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (139/800)⟩, ⟨26, true, (118327/1000000)⟩, ⟨478, true, (183039/1000000)⟩, ⟨468, true, (119391/1000000)⟩, ⟨579, true, (7603/62500)⟩, ⟨157, true, (110461/1000000)⟩, ⟨569, true, (93633/500000)⟩, ⟨79, true, (102019/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [43, 6, 69, 72, 18, 61], ⟨156, false, (554351/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,8, true⟩, [43, 58, 68, 35, 22, 63, 21], ⟨578, true, (196939/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [43, 58, 72, 73, 21, 10, 35], ⟨16, true, (118973/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [44, 59, 73, 74, 31, 7, 23], ⟨569, true, (191577/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,8, true⟩, [43, 62, 6, 67, 57, 54], ⟨78, false, (558947/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [44, 63, 7, 68, 81, 32], ⟨137, true, (88839/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [5, 66, 19, 11, 97, 96, 7], ⟨27, true, (29093/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [45, 65, 5, 12, 94, 26, 93], ⟨37, true, (155181/500000)⟩⟩]
def state10 : List Endpoint := [⟨37, true, (155181/500000)⟩, ⟨27, true, (29093/250000)⟩, ⟨137, true, (88839/500000)⟩, ⟨78, false, (558947/1000000)⟩, ⟨569, true, (191577/1000000)⟩, ⟨16, true, (118973/500000)⟩, ⟨578, true, (196939/1000000)⟩, ⟨156, false, (554351/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [0, 15, 75], ⟨39, true, (505381/1000000)⟩⟩, ⟨.polynomial 54, [31, 17, 72], ⟨14, true, (383447/1000000)⟩⟩, ⟨.polynomial 55, [94, 17, 14], ⟨59, true, (316667/1000000)⟩⟩, ⟨.polynomial 0, [8, 94, 70], ⟨18, true, (211973/500000)⟩⟩, ⟨.polynomial 56, [24, 95, 68], ⟨78, true, (345621/1000000)⟩⟩, ⟨.polynomial 57, [92, 27, 16], ⟨248, true, (312129/1000000)⟩⟩, ⟨.polynomial 58, [31, 28, 70], ⟨278, true, (85899/250000)⟩⟩, ⟨.polynomial 59, [87, 86, 28], ⟨357, true, (168197/500000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (168197/500000)⟩, ⟨278, true, (85899/250000)⟩, ⟨248, true, (312129/1000000)⟩, ⟨78, true, (345621/1000000)⟩, ⟨18, true, (211973/500000)⟩, ⟨59, true, (316667/1000000)⟩, ⟨14, true, (383447/1000000)⟩, ⟨39, true, (505381/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 2, [88, 85, 12], ⟨359, true, (377577/1000000)⟩⟩, ⟨.polynomial 60, [17, 87, 76], ⟨138, true, (1439/4000)⟩⟩, ⟨.polynomial 61, [12, 85, 75], ⟨139, true, (181839/500000)⟩⟩, ⟨.polynomial 62, [82, 30, 79], ⟨146, true, (80463/250000)⟩⟩, ⟨.polynomial 63, [83, 22, 78], ⟨148, true, (369039/1000000)⟩⟩, ⟨.polynomial 64, [56, 21, 97, 93, 39], ⟨346, true, (52757/500000)⟩⟩, ⟨.polynomial 4, [95, 91, 94, 3, 65], ⟨136, true, (35139/200000)⟩⟩, ⟨.polynomial 65, [13, 81, 11, 86, 62], ⟨17, true, (68861/500000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (68861/500000)⟩, ⟨136, true, (35139/200000)⟩, ⟨346, true, (52757/500000)⟩, ⟨148, true, (369039/1000000)⟩, ⟨146, true, (80463/250000)⟩, ⟨139, true, (181839/500000)⟩, ⟨138, true, (1439/4000)⟩, ⟨359, true, (377577/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [97, 87, 18, 90, 69], ⟨157, true, (112793/1000000)⟩⟩, ⟨.polynomial 7, [101, 83, 7, 88, 64], ⟨137, true, (35949/200000)⟩⟩, ⟨.polynomial 12, [109, 35, 108, 82, 21], ⟨689, true, (138591/1000000)⟩⟩, ⟨.polynomial 67, [13, 47, 104, 92, 74], ⟨489, true, (86809/500000)⟩⟩, ⟨.polynomial 14, [106, 1, 105, 83, 44], ⟨789, true, (27871/200000)⟩⟩, ⟨.polynomial 15, [96, 120, 107, 116, 61, 113, 80], ⟨237, true, (125911/500000)⟩⟩, ⟨.polynomial 68, [115, 4, 40, 49, 114, 106, 48], ⟨47, true, (165683/1000000)⟩⟩, ⟨.polynomial 69, [90, 22, 114, 12, 19, 100, 71], ⟨16, true, (251957/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (251957/1000000)⟩, ⟨47, true, (165683/1000000)⟩, ⟨237, true, (125911/500000)⟩, ⟨789, true, (27871/200000)⟩, ⟨489, true, (86809/500000)⟩, ⟨689, true, (138591/1000000)⟩, ⟨137, true, (35949/200000)⟩, ⟨157, true, (112793/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨16, true, (251957/1000000)⟩, ⟨47, true, (165683/1000000)⟩, ⟨237, true, (125911/500000)⟩, ⟨789, true, (27871/200000)⟩, ⟨489, true, (86809/500000)⟩, ⟨689, true, (138591/1000000)⟩, ⟨137, true, (35949/200000)⟩, ⟨157, true, (112793/1000000)⟩, ⟨17, true, (68861/500000)⟩, ⟨136, true, (35139/200000)⟩, ⟨346, true, (52757/500000)⟩, ⟨148, true, (369039/1000000)⟩, ⟨146, true, (80463/250000)⟩, ⟨359, true, (377577/1000000)⟩, ⟨357, true, (168197/500000)⟩, ⟨278, true, (85899/250000)⟩, ⟨78, true, (345621/1000000)⟩, ⟨59, true, (316667/1000000)⟩, ⟨39, true, (505381/1000000)⟩, ⟨27, true, (29093/250000)⟩, ⟨78, false, (558947/1000000)⟩, ⟨156, false, (554351/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨79, true, (102019/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨467, true, (33963/250000)⟩, ⟨567, true, (75197/500000)⟩, ⟨268, true, (49869/500000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨269, false, (138909/250000)⟩, ⟨135, false, (170657/200000)⟩, ⟨589, true, (186649/1000000)⟩, ⟨358, true, (143329/1000000)⟩, ⟨239, true, (431797/1000000)⟩, ⟨345, true, (29343/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨258, false, (353650169383/500000000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨14, false, (44201/62500)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨28, true, (16168455481/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 19, 21, 23, 25, 27, 31, 33, 39, 42, 43, 45, 46, 47, 48, 50, 52, 53, 64, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 22, [52, 18, 16, 64, 77, 62, 38], ⟨67, true, (183949/1000000)⟩⟩, ⟨.polynomial 70, [75, 65, 29, 34, 74, 14, 42], ⟨256, true, (171369/1000000)⟩⟩, ⟨.polynomial 23, [54, 35, 17, 66, 29, 64, 40], ⟨267, true, (170529/1000000)⟩⟩, ⟨.polynomial 71, [17, 14, 66, 64, 35, 61, 45], ⟨578, true, (44087/200000)⟩⟩, ⟨.polynomial 72, [89, 9, 77, 80, 26, 8, 47], ⟨46, true, (3417/25000)⟩⟩, ⟨.polynomial 73, [89, 8, 83, 76, 24, 36, 51], ⟨257, true, (69461/500000)⟩⟩, ⟨.polynomial 74, [7, 14, 64], ⟨14, true, (79281/200000)⟩⟩, ⟨.polynomial 29, [85, 15, 14], ⟨15, true, (68703/200000)⟩⟩]
def state14 : List Endpoint := [⟨15, true, (68703/200000)⟩, ⟨14, true, (79281/200000)⟩, ⟨257, true, (69461/500000)⟩, ⟨46, true, (3417/25000)⟩, ⟨578, true, (44087/200000)⟩, ⟨267, true, (170529/1000000)⟩, ⟨256, true, (171369/1000000)⟩, ⟨67, true, (183949/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 31, [8, 85, 63], ⟨18, true, (437957/1000000)⟩⟩, ⟨.polynomial 32, [8, 86, 61], ⟨78, true, (369949/1000000)⟩⟩, ⟨.polynomial 33, [9, 33, 61], ⟨69, true, (47371/125000)⟩⟩, ⟨.polynomial 34, [13, 83, 73], ⟨239, true, (218911/500000)⟩⟩, ⟨.polynomial 35, [9, 39, 64], ⟨278, true, (363267/1000000)⟩⟩, ⟨.polynomial 36, [10, 85, 64], ⟨269, true, (356529/1000000)⟩⟩, ⟨.polynomial 37, [24, 80, 39], ⟨347, true, (167183/500000)⟩⟩, ⟨.polynomial 40, [24, 80, 70], ⟨138, true, (72339/200000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (72339/200000)⟩, ⟨347, true, (167183/500000)⟩, ⟨269, true, (356529/1000000)⟩, ⟨278, true, (363267/1000000)⟩, ⟨239, true, (218911/500000)⟩, ⟨69, true, (47371/125000)⟩, ⟨78, true, (369949/1000000)⟩, ⟨18, true, (437957/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 41, [22, 78, 69], ⟨139, true, (73149/200000)⟩⟩, ⟨.polynomial 42, [82, 81, 22], ⟨389, true, (324591/1000000)⟩⟩, ⟨.polynomial 45, [25, 44, 74], ⟨156, true, (356187/1000000)⟩⟩, ⟨.polynomial 47, [9, 68], ⟨47, true, (10799/62500)⟩⟩, ⟨.polynomial 49, [2, 60], ⟨358, true, (18369/125000)⟩⟩, ⟨.polynomial 50, [34, 59], ⟨589, true, (8057/40000)⟩⟩, ⟨.polynomial 51, [14], ⟨13, true, (68703/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [73, 81, 31, 3, 40, 82, 80], ⟨579, true, (30603/250000)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (30603/250000)⟩, ⟨13, true, (68703/200000)⟩, ⟨589, true, (8057/40000)⟩, ⟨358, true, (18369/125000)⟩, ⟨47, true, (10799/62500)⟩, ⟨156, true, (356187/1000000)⟩, ⟨389, true, (324591/1000000)⟩, ⟨139, true, (73149/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 31, 32, 102, 19, 52, 36], ⟨467, true, (4803/31250)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 1, 48, 103, 47, 23, 11], ⟨267, true, (87351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [46, 78, 103, 25, 102, 29], ⟨689, true, (138657/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 0, 16, 104, 113, 102, 15], ⟨236, true, (28019/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [74, 1, 17, 105, 110, 99], ⟨268, true, (100117/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 39, 102, 1, 23, 43, 53], ⟨567, true, (19517/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [59, 81, 102, 4, 101, 3], ⟨789, true, (69683/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [74, 0, 103, 18, 112, 107], ⟨79, true, (51043/500000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨567, true, (19517/125000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨236, true, (28019/200000)⟩, ⟨689, true, (138657/1000000)⟩, ⟨267, true, (87351/500000)⟩, ⟨467, true, (4803/31250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨567, true, (19517/125000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨236, true, (28019/200000)⟩, ⟨467, true, (4803/31250)⟩, ⟨13, true, (68703/200000)⟩, ⟨589, true, (8057/40000)⟩, ⟨358, true, (18369/125000)⟩, ⟨47, true, (10799/62500)⟩, ⟨156, true, (356187/1000000)⟩, ⟨139, true, (73149/200000)⟩, ⟨138, true, (72339/200000)⟩, ⟨347, true, (167183/500000)⟩, ⟨239, true, (218911/500000)⟩, ⟨78, true, (369949/1000000)⟩, ⟨18, true, (437957/1000000)⟩, ⟨14, true, (79281/200000)⟩, ⟨578, true, (44087/200000)⟩, ⟨137, true, (35949/200000)⟩, ⟨17, true, (68861/500000)⟩, ⟨136, true, (35139/200000)⟩, ⟨346, true, (52757/500000)⟩, ⟨148, true, (369039/1000000)⟩, ⟨146, true, (80463/250000)⟩, ⟨359, true, (377577/1000000)⟩, ⟨357, true, (168197/500000)⟩, ⟨78, false, (558947/1000000)⟩, ⟨156, false, (554351/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨345, true, (29343/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨258, false, (353650169383/500000000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13, 15, 16, 17, 20, 22, 23, 25, 28, 38, 40, 41, 42, 43, 44, 45, 46, 52, 53, 54, 56, 60, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [41, 24, 21, 22, 25, 57, 55], ⟨569, true, (202837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 57, 20, 14, 67, 60], ⟨157, true, (22641/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 58, 21, 15, 27, 59, 57], ⟨579, true, (124737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [35, 13, 24, 68, 70, 61, 26], ⟨468, true, (24617/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 2, 23, 30, 71, 62, 27], ⟨478, true, (201823/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [44, 4, 67, 70, 71, 16], ⟨136, true, (88019/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [44, 56, 69, 70, 12, 26, 22], ⟨16, true, (258399/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [45, 57, 70, 71, 32, 4, 14], ⟨569, true, (101661/500000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (101661/500000)⟩, ⟨16, true, (258399/1000000)⟩, ⟨136, true, (88019/500000)⟩, ⟨478, true, (201823/1000000)⟩, ⟨468, true, (24617/200000)⟩, ⟨579, true, (124737/1000000)⟩, ⟨157, true, (22641/200000)⟩, ⟨569, true, (202837/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [44, 60, 3, 64, 25, 24], ⟨17, true, (142323/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 61, 4, 65, 77, 21], ⟨137, true, (180077/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [38, 64, 12, 8, 90, 89, 39], ⟨27, true, (116497/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [46, 63, 29, 9, 89, 17, 88], ⟨37, true, (163257/500000)⟩⟩, ⟨.polynomial 53, [0, 12, 72], ⟨39, true, (326/625)⟩⟩, ⟨.polynomial 54, [22, 4, 69], ⟨14, true, (408107/1000000)⟩⟩, ⟨.polynomial 0, [7, 89, 67], ⟨18, true, (444399/1000000)⟩⟩, ⟨.polynomial 57, [86, 18, 11], ⟨248, true, (158101/500000)⟩⟩]
def state19 : List Endpoint := [⟨248, true, (158101/500000)⟩, ⟨18, true, (444399/1000000)⟩, ⟨14, true, (408107/1000000)⟩, ⟨39, true, (326/625)⟩, ⟨37, true, (163257/500000)⟩, ⟨27, true, (116497/1000000)⟩, ⟨137, true, (180077/1000000)⟩, ⟨17, true, (142323/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 59, [81, 80, 18], ⟨357, true, (42767/125000)⟩⟩, ⟨.polynomial 2, [82, 79, 9], ⟨359, true, (194661/500000)⟩⟩, ⟨.polynomial 60, [12, 81, 71], ⟨138, true, (181019/500000)⟩⟩, ⟨.polynomial 61, [9, 79, 70], ⟨139, true, (366077/1000000)⟩⟩, ⟨.polynomial 62, [76, 25, 74], ⟨146, true, (21231/62500)⟩⟩, ⟨.polynomial 63, [77, 16, 73], ⟨148, true, (387823/1000000)⟩⟩, ⟨.polynomial 64, [55, 16, 90, 87, 54], ⟨346, true, (105907/1000000)⟩⟩, ⟨.polynomial 4, [89, 85, 88, 3, 62], ⟨136, true, (176093/1000000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (176093/1000000)⟩, ⟨346, true, (105907/1000000)⟩, ⟨148, true, (387823/1000000)⟩, ⟨146, true, (21231/62500)⟩, ⟨139, true, (366077/1000000)⟩, ⟨138, true, (181019/500000)⟩, ⟨359, true, (194661/500000)⟩, ⟨357, true, (42767/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [10, 76, 9, 80, 60], ⟨17, true, (72709/500000)⟩⟩, ⟨.polynomial 66, [91, 81, 15, 84, 66], ⟨157, true, (113271/1000000)⟩⟩, ⟨.polynomial 7, [94, 78, 7, 82, 62], ⟨137, true, (36027/200000)⟩⟩, ⟨.polynomial 12, [102, 28, 101, 77, 54], ⟨689, true, (138659/1000000)⟩⟩, ⟨.polynomial 67, [12, 35, 97, 86, 71], ⟨489, true, (181299/1000000)⟩⟩, ⟨.polynomial 15, [89, 109, 99, 107, 43, 105, 75], ⟨237, true, (31621/125000)⟩⟩, ⟨.polynomial 69, [83, 17, 105, 10, 15, 92, 67], ⟨16, true, (25957/100000)⟩⟩, ⟨.polynomial 22, [81, 18, 46, 93, 106, 91, 68], ⟨67, true, (191851/1000000)⟩⟩]
def state21 : List Endpoint := [⟨67, true, (191851/1000000)⟩, ⟨16, true, (25957/100000)⟩, ⟨237, true, (31621/125000)⟩, ⟨489, true, (181299/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨137, true, (36027/200000)⟩, ⟨157, true, (113271/1000000)⟩, ⟨17, true, (72709/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨67, true, (191851/1000000)⟩, ⟨16, true, (25957/100000)⟩, ⟨237, true, (31621/125000)⟩, ⟨489, true, (181299/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨137, true, (36027/200000)⟩, ⟨157, true, (113271/1000000)⟩, ⟨17, true, (72709/500000)⟩, ⟨136, true, (176093/1000000)⟩, ⟨346, true, (105907/1000000)⟩, ⟨148, true, (387823/1000000)⟩, ⟨146, true, (21231/62500)⟩, ⟨359, true, (194661/500000)⟩, ⟨357, true, (42767/125000)⟩, ⟨27, true, (116497/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨236, true, (28019/200000)⟩, ⟨467, true, (4803/31250)⟩, ⟨589, true, (8057/40000)⟩, ⟨358, true, (18369/125000)⟩, ⟨47, true, (10799/62500)⟩, ⟨239, true, (218911/500000)⟩, ⟨156, false, (554351/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨345, true, (29343/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 21, 32, 33, 35, 36, 37, 39, 40, 41, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 70, [66, 56, 27, 23, 65, 12, 36], ⟨256, true, (21781/125000)⟩⟩, ⟨.polynomial 71, [14, 11, 56, 54, 22, 51, 38], ⟨578, true, (231087/1000000)⟩⟩, ⟨.polynomial 72, [77, 6, 67, 70, 27, 5, 40], ⟨46, true, (137807/1000000)⟩⟩, ⟨.polynomial 73, [77, 19, 73, 66, 17, 23, 43], ⟨257, true, (70521/500000)⟩⟩, ⟨.polynomial 74, [26, 11, 54], ⟨14, true, (205601/500000)⟩⟩, ⟨.polynomial 29, [75, 12, 11], ⟨15, true, (351689/1000000)⟩⟩, ⟨.polynomial 31, [7, 75, 53], ⟨18, true, (44557/100000)⟩⟩, ⟨.polynomial 32, [7, 76, 51], ⟨78, true, (377851/1000000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (377851/1000000)⟩, ⟨18, true, (44557/100000)⟩, ⟨15, true, (351689/1000000)⟩, ⟨14, true, (205601/500000)⟩, ⟨257, true, (70521/500000)⟩, ⟨46, true, (137807/1000000)⟩, ⟨578, true, (231087/1000000)⟩, ⟨256, true, (21781/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [8, 23, 51], ⟨69, true, (386937/1000000)⟩⟩, ⟨.polynomial 75, [27, 8, 68], ⟨235, true, (407343/1000000)⟩⟩, ⟨.polynomial 34, [12, 74, 64], ⟨239, true, (54871/125000)⟩⟩, ⟨.polynomial 37, [20, 69, 30], ⟨347, true, (352603/1000000)⟩⟩, ⟨.polynomial 40, [20, 69, 59], ⟨138, true, (362093/1000000)⟩⟩, ⟨.polynomial 41, [18, 67, 58], ⟨139, true, (73227/200000)⟩⟩, ⟨.polynomial 42, [71, 70, 18], ⟨389, true, (324659/1000000)⟩⟩, ⟨.polynomial 47, [7, 57], ⟨47, true, (7059/40000)⟩⟩]
def state23 : List Endpoint := [⟨47, true, (7059/40000)⟩, ⟨389, true, (324659/1000000)⟩, ⟨139, true, (73227/200000)⟩, ⟨138, true, (362093/1000000)⟩, ⟨347, true, (352603/1000000)⟩, ⟨239, true, (54871/125000)⟩, ⟨235, true, (407343/1000000)⟩, ⟨69, true, (386937/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [1, 51], ⟨358, true, (146983/1000000)⟩⟩, ⟨.polynomial 50, [29, 50], ⟨589, true, (207691/1000000)⟩⟩, ⟨.polynomial 76, [28, 48], ⟨489, true, (188473/1000000)⟩⟩, ⟨.polynomial 51, [13], ⟨13, true, (351689/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 26, 27, 90, 17, 47, 31], ⟨467, true, (39157/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 25, 12, 90, 97, 88, 10], ⟨236, true, (35099/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 38, 37, 14, 98, 89, 11], ⟨237, true, (253883/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 32, 88, 1, 19, 36, 49], ⟨567, true, (157387/1000000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (157387/1000000)⟩, ⟨237, true, (253883/1000000)⟩, ⟨236, true, (35099/250000)⟩, ⟨467, true, (39157/250000)⟩, ⟨13, true, (351689/1000000)⟩, ⟨489, true, (188473/1000000)⟩, ⟨589, true, (207691/1000000)⟩, ⟨358, true, (146983/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [61, 35, 32, 33, 36, 75, 73], ⟨569, true, (213711/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [62, 75, 30, 13, 85, 78], ⟨157, true, (56641/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 0, 31, 39, 87, 78, 36], ⟨478, true, (211213/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [62, 2, 83, 86, 17, 16], ⟨236, true, (17573/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [63, 3, 84, 87, 88, 14], ⟨136, true, (176103/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [63, 73, 86, 87, 9, 36, 22], ⟨16, true, (266189/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [62, 76, 3, 80, 25, 23], ⟨17, true, (29229/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [63, 77, 4, 81, 93, 18], ⟨137, true, (36029/200000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (36029/200000)⟩, ⟨17, true, (29229/200000)⟩, ⟨16, true, (266189/1000000)⟩, ⟨136, true, (176103/1000000)⟩, ⟨236, true, (17573/125000)⟩, ⟨478, true, (211213/1000000)⟩, ⟨157, true, (56641/500000)⟩, ⟨569, true, (213711/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨137, true, (36029/200000)⟩, ⟨17, true, (29229/200000)⟩, ⟨16, true, (266189/1000000)⟩, ⟨136, true, (176103/1000000)⟩, ⟨236, true, (17573/125000)⟩, ⟨478, true, (211213/1000000)⟩, ⟨157, true, (56641/500000)⟩, ⟨569, true, (213711/1000000)⟩, ⟨567, true, (157387/1000000)⟩, ⟨237, true, (253883/1000000)⟩, ⟨467, true, (39157/250000)⟩, ⟨13, true, (351689/1000000)⟩, ⟨489, true, (188473/1000000)⟩, ⟨589, true, (207691/1000000)⟩, ⟨358, true, (146983/1000000)⟩, ⟨47, true, (7059/40000)⟩, ⟨78, true, (377851/1000000)⟩, ⟨578, true, (231087/1000000)⟩, ⟨256, true, (21781/125000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨156, false, (554351/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨345, true, (29343/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 24, 30, 31, 36, 47, 48, 49, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [23, 46, 8, 6, 72, 71, 24], ⟨27, true, (116501/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [31, 45, 18, 7, 71, 12, 70], ⟨37, true, (165667/500000)⟩⟩, ⟨.polynomial 53, [0, 22, 54], ⟨39, true, (26321/50000)⟩⟩, ⟨.polynomial 54, [18, 4, 51], ⟨14, true, (20781/50000)⟩⟩, ⟨.polynomial 0, [6, 71, 49], ⟨18, true, (452189/1000000)⟩⟩, ⟨.polynomial 77, [9, 23, 62], ⟨235, true, (50979/125000)⟩⟩, ⟨.polynomial 1, [15, 68, 58], ⟨239, true, (439883/1000000)⟩⟩, ⟨.polynomial 59, [64, 63, 15], ⟨357, true, (343387/1000000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (343387/1000000)⟩, ⟨239, true, (439883/1000000)⟩, ⟨235, true, (50979/125000)⟩, ⟨18, true, (452189/1000000)⟩, ⟨14, true, (20781/50000)⟩, ⟨39, true, (26321/50000)⟩, ⟨37, true, (165667/500000)⟩, ⟨27, true, (116501/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 2, [65, 62, 15], ⟨359, true, (399711/1000000)⟩⟩, ⟨.polynomial 60, [12, 64, 54], ⟨138, true, (362103/1000000)⟩⟩, ⟨.polynomial 61, [10, 62, 53], ⟨139, true, (73229/200000)⟩⟩, ⟨.polynomial 62, [59, 21, 57], ⟨146, true, (85657/250000)⟩⟩, ⟨.polynomial 63, [60, 17, 56], ⟨148, true, (397213/1000000)⟩⟩, ⟨.polynomial 78, [7, 67, 6, 70, 47], ⟨236, true, (140817/1000000)⟩⟩, ⟨.polynomial 64, [42, 17, 74, 71, 41], ⟨346, true, (52959/500000)⟩⟩, ⟨.polynomial 4, [73, 69, 72, 4, 49], ⟨136, true, (35221/200000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (35221/200000)⟩, ⟨346, true, (52959/500000)⟩, ⟨236, true, (140817/1000000)⟩, ⟨148, true, (397213/1000000)⟩, ⟨146, true, (85657/250000)⟩, ⟨139, true, (73229/200000)⟩, ⟨138, true, (362103/1000000)⟩, ⟨359, true, (399711/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 65, [12, 60, 11, 64, 47], ⟨17, true, (37007/250000)⟩⟩, ⟨.polynomial 66, [75, 65, 17, 68, 53], ⟨157, true, (28321/250000)⟩⟩, ⟨.polynomial 7, [78, 62, 8, 66, 49], ⟨137, true, (90073/500000)⟩⟩, ⟨.polynomial 22, [61, 16, 35, 73, 86, 71, 51], ⟨67, true, (19433/100000)⟩⟩, ⟨.polynomial 70, [84, 74, 46, 13, 83, 11, 55], ⟨256, true, (44043/250000)⟩⟩, ⟨.polynomial 71, [13, 8, 74, 72, 35, 69, 57], ⟨578, true, (235539/1000000)⟩⟩, ⟨.polynomial 72, [95, 41, 85, 88, 46, 34, 59], ⟨46, true, (34711/250000)⟩⟩, ⟨.polynomial 73, [95, 44, 91, 84, 22, 36, 62], ⟨257, true, (14193/100000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (14193/100000)⟩, ⟨46, true, (34711/250000)⟩, ⟨578, true, (235539/1000000)⟩, ⟨256, true, (44043/250000)⟩, ⟨67, true, (19433/100000)⟩, ⟨137, true, (90073/500000)⟩, ⟨157, true, (28321/250000)⟩, ⟨17, true, (37007/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [39, 7, 72], ⟨14, true, (417503/1000000)⟩⟩, ⟨.polynomial 29, [93, 8, 7], ⟨15, true, (44289/125000)⟩⟩, ⟨.polynomial 32, [6, 93, 68], ⟨78, true, (38033/100000)⟩⟩, ⟨.polynomial 75, [13, 6, 84], ⟨235, true, (409989/1000000)⟩⟩, ⟨.polynomial 40, [12, 83, 73], ⟨138, true, (72421/200000)⟩⟩, ⟨.polynomial 45, [11, 37, 75], ⟨156, true, (363671/1000000)⟩⟩, ⟨.polynomial 47, [3, 71], ⟨47, true, (177633/1000000)⟩⟩, ⟨.polynomial 50, [22, 63], ⟨589, true, (213233/1000000)⟩⟩]
def state29 : List Endpoint := [⟨589, true, (213233/1000000)⟩, ⟨47, true, (177633/1000000)⟩, ⟨156, true, (363671/1000000)⟩, ⟨138, true, (72421/200000)⟩, ⟨235, true, (409989/1000000)⟩, ⟨78, true, (38033/100000)⟩, ⟨15, true, (44289/125000)⟩, ⟨14, true, (417503/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 76, [19, 61], ⟨489, true, (48259/250000)⟩⟩, ⟨.polynomial 51, [7], ⟨13, true, (44289/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 16, 17, 102, 11, 60, 22], ⟨467, true, (78633/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [74, 56, 55, 8, 109, 100, 28], ⟨237, true, (255347/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 21, 99, 22, 12, 28, 61], ⟨567, true, (157731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [73, 25, 21, 22, 28, 86, 84], ⟨569, true, (219021/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [65, 8, 22, 95, 66, 98], ⟨346, true, (105919/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 21, 20, 31, 98, 89, 26], ⟨478, true, (3366/15625)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (3366/15625)⟩, ⟨346, true, (105919/1000000)⟩, ⟨569, true, (219021/1000000)⟩, ⟨567, true, (157731/1000000)⟩, ⟨237, true, (255347/1000000)⟩, ⟨467, true, (78633/500000)⟩, ⟨13, true, (44289/125000)⟩, ⟨489, true, (48259/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨478, true, (3366/15625)⟩, ⟨346, true, (105919/1000000)⟩, ⟨569, true, (219021/1000000)⟩, ⟨567, true, (157731/1000000)⟩, ⟨237, true, (255347/1000000)⟩, ⟨467, true, (78633/500000)⟩, ⟨13, true, (44289/125000)⟩, ⟨489, true, (48259/250000)⟩, ⟨589, true, (213233/1000000)⟩, ⟨47, true, (177633/1000000)⟩, ⟨138, true, (72421/200000)⟩, ⟨235, true, (409989/1000000)⟩, ⟨78, true, (38033/100000)⟩, ⟨14, true, (417503/1000000)⟩, ⟨578, true, (235539/1000000)⟩, ⟨256, true, (44043/250000)⟩, ⟨157, true, (28321/250000)⟩, ⟨17, true, (37007/250000)⟩, ⟨136, true, (35221/200000)⟩, ⟨239, true, (439883/1000000)⟩, ⟨18, true, (452189/1000000)⟩, ⟨27, true, (116501/1000000)⟩, ⟨358, true, (146983/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 19, 22, 23, 24, 33, 35, 39, 54, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [36, 2, 55, 58, 11, 19], ⟨236, true, (5647/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [36, 45, 57, 58, 7, 18, 21], ⟨16, true, (134879/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [35, 47, 2, 51, 15, 22], ⟨17, true, (148349/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [36, 48, 3, 52, 64, 13], ⟨137, true, (180147/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [36, 49, 18, 20, 75, 10, 74], ⟨37, true, (66629/200000)⟩⟩, ⟨.polynomial 53, [0, 29, 58], ⟨39, true, (528231/1000000)⟩⟩, ⟨.polynomial 54, [15, 3, 55], ⟨14, true, (209491/500000)⟩⟩, ⟨.polynomial 0, [5, 75, 53], ⟨18, true, (227879/500000)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (227879/500000)⟩, ⟨14, true, (209491/500000)⟩, ⟨39, true, (528231/1000000)⟩, ⟨37, true, (66629/200000)⟩, ⟨137, true, (180147/1000000)⟩, ⟨17, true, (148349/1000000)⟩, ⟨16, true, (134879/500000)⟩, ⟨236, true, (5647/40000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [7, 23, 66], ⟨235, true, (410347/1000000)⟩⟩, ⟨.polynomial 1, [13, 72, 62], ⟨239, true, (441347/1000000)⟩⟩, ⟨.polynomial 59, [68, 67, 13], ⟨357, true, (343731/1000000)⟩⟩, ⟨.polynomial 2, [69, 66, 13], ⟨359, true, (405021/1000000)⟩⟩, ⟨.polynomial 62, [61, 17, 59], ⟨146, true, (171633/500000)⟩⟩, ⟨.polynomial 63, [62, 13, 58], ⟨148, true, (25089/62500)⟩⟩, ⟨.polynomial 78, [5, 69, 4, 72, 50], ⟨236, true, (70739/500000)⟩⟩, ⟨.polynomial 65, [8, 60, 7, 64, 48], ⟨17, true, (14921/100000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (14921/100000)⟩, ⟨236, true, (70739/500000)⟩, ⟨148, true, (25089/62500)⟩, ⟨146, true, (171633/500000)⟩, ⟨359, true, (405021/1000000)⟩, ⟨357, true, (343731/1000000)⟩, ⟨239, true, (441347/1000000)⟩, ⟨235, true, (410347/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [75, 65, 12, 68, 54], ⟨157, true, (22657/200000)⟩⟩, ⟨.polynomial 22, [61, 11, 29, 72, 85, 70, 51], ⟨67, true, (97583/500000)⟩⟩, ⟨.polynomial 70, [83, 73, 47, 8, 82, 6, 55], ⟨256, true, (88617/500000)⟩⟩, ⟨.polynomial 71, [8, 5, 73, 71, 41, 68, 57], ⟨578, true, (237439/1000000)⟩⟩, ⟨.polynomial 72, [94, 43, 84, 87, 47, 27, 59], ⟨46, true, (8719/62500)⟩⟩, ⟨.polynomial 73, [94, 46, 90, 83, 42, 29, 62], ⟨257, true, (142713/1000000)⟩⟩, ⟨.polynomial 74, [31, 6, 71], ⟨14, true, (419843/1000000)⟩⟩, ⟨.polynomial 29, [92, 7, 6], ⟨15, true, (71099/200000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (71099/200000)⟩, ⟨14, true, (419843/1000000)⟩, ⟨257, true, (142713/1000000)⟩, ⟨46, true, (8719/62500)⟩, ⟨578, true, (237439/1000000)⟩, ⟨256, true, (88617/500000)⟩, ⟨67, true, (97583/500000)⟩, ⟨157, true, (22657/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 32, [6, 92, 68], ⟨78, true, (190583/500000)⟩⟩, ⟨.polynomial 75, [10, 6, 83], ⟨235, true, (6433/15625)⟩⟩, ⟨.polynomial 47, [1, 69], ⟨47, true, (178023/1000000)⟩⟩, ⟨.polynomial 50, [15, 61], ⟨589, true, (108033/500000)⟩⟩, ⟨.polynomial 76, [14, 59], ⟨489, true, (195083/1000000)⟩⟩, ⟨.polynomial 51, [5], ⟨13, true, (71099/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 13, 14, 99, 9, 59, 17], ⟨467, true, (31497/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [72, 56, 55, 6, 106, 97, 21], ⟨237, true, (32047/125000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (32047/125000)⟩, ⟨467, true, (31497/200000)⟩, ⟨13, true, (71099/200000)⟩, ⟨489, true, (195083/1000000)⟩, ⟨589, true, (108033/500000)⟩, ⟨47, true, (178023/1000000)⟩, ⟨235, true, (6433/15625)⟩, ⟨78, true, (190583/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 33, 96, 17, 10, 21, 60], ⟨567, true, (157919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [71, 20, 51, 34, 21, 83, 81], ⟨569, true, (110721/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 17, 30, 23, 94, 85, 20], ⟨478, true, (217243/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [71, 1, 90, 93, 9, 25], ⟨236, true, (28341/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [71, 80, 92, 93, 6, 20, 28], ⟨16, true, (271509/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [70, 82, 2, 86, 14, 29], ⟨17, true, (149357/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [70, 83, 18, 21, 109, 8, 108], ⟨37, true, (333951/1000000)⟩⟩, ⟨.polynomial 53, [0, 63, 92], ⟨39, true, (529037/1000000)⟩⟩]
def state35 : List Endpoint := [⟨39, true, (529037/1000000)⟩, ⟨37, true, (333951/1000000)⟩, ⟨17, true, (149357/1000000)⟩, ⟨16, true, (271509/1000000)⟩, ⟨236, true, (28341/200000)⟩, ⟨478, true, (217243/1000000)⟩, ⟨569, true, (110721/500000)⟩, ⟨567, true, (157919/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨39, true, (529037/1000000)⟩, ⟨17, true, (149357/1000000)⟩, ⟨16, true, (271509/1000000)⟩, ⟨236, true, (28341/200000)⟩, ⟨478, true, (217243/1000000)⟩, ⟨569, true, (110721/500000)⟩, ⟨567, true, (157919/1000000)⟩, ⟨237, true, (32047/125000)⟩, ⟨467, true, (31497/200000)⟩, ⟨489, true, (195083/1000000)⟩, ⟨589, true, (108033/500000)⟩, ⟨47, true, (178023/1000000)⟩, ⟨78, true, (190583/500000)⟩, ⟨256, true, (88617/500000)⟩, ⟨157, true, (22657/200000)⟩, ⟨137, true, (180147/1000000)⟩, ⟨346, true, (105919/1000000)⟩, ⟨136, true, (35221/200000)⟩, ⟨27, true, (116501/1000000)⟩, ⟨358, true, (146983/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 21, 23, 36, 41, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [11, 1, 46], ⟨14, true, (21019/50000)⟩⟩, ⟨.polynomial 0, [3, 64, 44], ⟨18, true, (457509/1000000)⟩⟩, ⟨.polynomial 77, [5, 15, 57], ⟨235, true, (411939/1000000)⟩⟩, ⟨.polynomial 1, [10, 61, 53], ⟨239, true, (55297/125000)⟩⟩, ⟨.polynomial 59, [59, 58, 10], ⟨357, true, (343919/1000000)⟩⟩, ⟨.polynomial 2, [60, 57, 10], ⟨359, true, (203721/500000)⟩⟩, ⟨.polynomial 62, [52, 14, 50], ⟨146, true, (68697/200000)⟩⟩, ⟨.polynomial 63, [53, 11, 49], ⟨148, true, (403243/1000000)⟩⟩]
def state36 : List Endpoint := [⟨148, true, (403243/1000000)⟩, ⟨146, true, (68697/200000)⟩, ⟨359, true, (203721/500000)⟩, ⟨357, true, (343919/1000000)⟩, ⟨239, true, (55297/125000)⟩, ⟨235, true, (411939/1000000)⟩, ⟨18, true, (457509/1000000)⟩, ⟨14, true, (21019/50000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 78, [5, 60, 4, 63, 41], ⟨236, true, (141913/1000000)⟩⟩, ⟨.polynomial 65, [8, 51, 7, 55, 39], ⟨17, true, (149747/1000000)⟩⟩, ⟨.polynomial 22, [51, 10, 22, 62, 73, 60, 41], ⟨67, true, (97743/500000)⟩⟩, ⟨.polynomial 70, [71, 63, 37, 7, 70, 5, 45], ⟨256, true, (177787/1000000)⟩⟩, ⟨.polynomial 71, [7, 4, 63, 61, 31, 58, 47], ⟨578, true, (238279/1000000)⟩⟩, ⟨.polynomial 72, [82, 33, 72, 75, 37, 22, 49], ⟨46, true, (699/5000)⟩⟩, ⟨.polynomial 73, [82, 36, 78, 71, 32, 24, 52], ⟨257, true, (71557/500000)⟩⟩, ⟨.polynomial 74, [26, 5, 61], ⟨14, true, (42077/100000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (42077/100000)⟩, ⟨257, true, (71557/500000)⟩, ⟨46, true, (699/5000)⟩, ⟨578, true, (238279/1000000)⟩, ⟨256, true, (177787/1000000)⟩, ⟨67, true, (97743/500000)⟩, ⟨17, true, (149747/1000000)⟩, ⟨236, true, (141913/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 29, [80, 6, 30], ⟨15, true, (5563/15625)⟩⟩, ⟨.polynomial 32, [6, 80, 58], ⟨78, true, (190743/500000)⟩⟩, ⟨.polynomial 75, [9, 6, 73], ⟨235, true, (4127/10000)⟩⟩, ⟨.polynomial 47, [1, 59], ⟨47, true, (44543/250000)⟩⟩, ⟨.polynomial 50, [14, 51], ⟨589, true, (217357/1000000)⟩⟩, ⟨.polynomial 76, [13, 49], ⟨489, true, (195967/1000000)⟩⟩, ⟨.polynomial 51, [5], ⟨13, true, (5563/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [62, 37, 13, 87, 9, 49, 16], ⟨467, true, (157573/1000000)⟩⟩]
def state38 : List Endpoint := [⟨467, true, (157573/1000000)⟩, ⟨13, true, (5563/15625)⟩, ⟨489, true, (195967/1000000)⟩, ⟨589, true, (217357/1000000)⟩, ⟨47, true, (44543/250000)⟩, ⟨235, true, (4127/10000)⟩, ⟨78, true, (190743/500000)⟩, ⟨15, true, (5563/15625)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 46, 45, 6, 94, 85, 20], ⟨237, true, (64247/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 41, 84, 16, 10, 20, 50], ⟨567, true, (158017/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [61, 19, 43, 42, 20, 73, 71], ⟨569, true, (222521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 41, 42, 22, 83, 75, 19], ⟨478, true, (54511/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [61, 1, 80, 83, 9, 24], ⟨236, true, (3551/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [61, 70, 82, 83, 6, 19, 27], ⟨16, true, (17021/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [60, 72, 2, 76, 14, 28], ⟨17, true, (74907/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [60, 73, 18, 45, 97, 8, 96], ⟨37, true, (66863/200000)⟩⟩]
def state39 : List Endpoint := [⟨37, true, (66863/200000)⟩, ⟨17, true, (74907/500000)⟩, ⟨16, true, (17021/62500)⟩, ⟨236, true, (3551/25000)⟩, ⟨478, true, (54511/250000)⟩, ⟨569, true, (222521/1000000)⟩, ⟨567, true, (158017/1000000)⟩, ⟨237, true, (64247/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨37, true, (66863/200000)⟩, ⟨17, true, (74907/500000)⟩, ⟨16, true, (17021/62500)⟩, ⟨236, true, (3551/25000)⟩, ⟨478, true, (54511/250000)⟩, ⟨569, true, (222521/1000000)⟩, ⟨567, true, (158017/1000000)⟩, ⟨237, true, (64247/250000)⟩, ⟨467, true, (157573/1000000)⟩, ⟨489, true, (195967/1000000)⟩, ⟨589, true, (217357/1000000)⟩, ⟨47, true, (44543/250000)⟩, ⟨78, true, (190743/500000)⟩, ⟨256, true, (177787/1000000)⟩, ⟨157, true, (22657/200000)⟩, ⟨137, true, (180147/1000000)⟩, ⟨346, true, (105919/1000000)⟩, ⟨136, true, (35221/200000)⟩, ⟨27, true, (116501/1000000)⟩, ⟨358, true, (146983/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 20, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [0, 21, 50], ⟨39, true, (529401/1000000)⟩⟩, ⟨.polynomial 54, [12, 2, 47], ⟨14, true, (210493/500000)⟩⟩, ⟨.polynomial 0, [4, 65, 45], ⟨18, true, (14323/31250)⟩⟩, ⟨.polynomial 77, [6, 16, 58], ⟨235, true, (412827/1000000)⟩⟩, ⟨.polynomial 1, [11, 62, 54], ⟨239, true, (110747/250000)⟩⟩, ⟨.polynomial 59, [60, 59, 11], ⟨357, true, (344017/1000000)⟩⟩, ⟨.polynomial 2, [61, 58, 11], ⟨359, true, (408521/1000000)⟩⟩, ⟨.polynomial 62, [53, 15, 51], ⟨146, true, (343573/1000000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (343573/1000000)⟩, ⟨359, true, (408521/1000000)⟩, ⟨357, true, (344017/1000000)⟩, ⟨239, true, (110747/250000)⟩, ⟨235, true, (412827/1000000)⟩, ⟨18, true, (14323/31250)⟩, ⟨14, true, (210493/500000)⟩, ⟨39, true, (529401/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [54, 12, 50], ⟨148, true, (101011/250000)⟩⟩, ⟨.polynomial 78, [5, 61, 4, 64, 42], ⟨236, true, (71081/500000)⟩⟩, ⟨.polynomial 65, [8, 52, 7, 56, 40], ⟨17, true, (18749/125000)⟩⟩, ⟨.polynomial 22, [52, 10, 23, 63, 74, 61, 42], ⟨67, true, (195619/1000000)⟩⟩, ⟨.polynomial 70, [72, 64, 38, 7, 71, 5, 46], ⟨256, true, (178063/1000000)⟩⟩, ⟨.polynomial 71, [7, 4, 64, 62, 32, 59, 48], ⟨578, true, (238657/1000000)⟩⟩, ⟨.polynomial 72, [83, 34, 73, 76, 38, 23, 50], ⟨46, true, (17491/125000)⟩⟩, ⟨.polynomial 73, [83, 37, 79, 72, 33, 25, 53], ⟨257, true, (143297/1000000)⟩⟩]
def state41 : List Endpoint := [⟨257, true, (143297/1000000)⟩, ⟨46, true, (17491/125000)⟩, ⟨578, true, (238657/1000000)⟩, ⟨256, true, (178063/1000000)⟩, ⟨67, true, (195619/1000000)⟩, ⟨17, true, (18749/125000)⟩, ⟨236, true, (71081/500000)⟩, ⟨148, true, (101011/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 74, [27, 5, 62], ⟨14, true, (105291/250000)⟩⟩, ⟨.polynomial 29, [81, 6, 31], ⟨15, true, (356277/1000000)⟩⟩, ⟨.polynomial 32, [6, 81, 59], ⟨78, true, (381619/1000000)⟩⟩, ⟨.polynomial 75, [9, 6, 74], ⟨235, true, (16529/40000)⟩⟩, ⟨.polynomial 47, [1, 60], ⟨47, true, (35647/200000)⟩⟩, ⟨.polynomial 50, [14, 52], ⟨589, true, (217933/1000000)⟩⟩, ⟨.polynomial 76, [13, 50], ⟨489, true, (49089/250000)⟩⟩, ⟨.polynomial 51, [5], ⟨13, true, (356277/1000000)⟩⟩]
def state42 : List Endpoint := [⟨13, true, (356277/1000000)⟩, ⟨489, true, (49089/250000)⟩, ⟨589, true, (217933/1000000)⟩, ⟨47, true, (35647/200000)⟩, ⟨235, true, (16529/40000)⟩, ⟨78, true, (381619/1000000)⟩, ⟨15, true, (356277/1000000)⟩, ⟨14, true, (105291/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 38, 13, 88, 9, 50, 16], ⟨467, true, (15761/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 47, 46, 6, 95, 86, 20], ⟨237, true, (16083/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 42, 85, 16, 10, 20, 51], ⟨567, true, (9879/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [62, 19, 44, 43, 20, 74, 72], ⟨569, true, (222999/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 42, 43, 22, 84, 76, 19], ⟨478, true, (109201/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [62, 1, 81, 84, 9, 24], ⟨236, true, (142229/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [62, 71, 83, 84, 6, 19, 27], ⟨16, true, (3409/12500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [61, 73, 2, 77, 14, 28], ⟨17, true, (75011/500000)⟩⟩]
def state43 : List Endpoint := [⟨17, true, (75011/500000)⟩, ⟨16, true, (3409/12500)⟩, ⟨236, true, (142229/1000000)⟩, ⟨478, true, (109201/500000)⟩, ⟨569, true, (222999/1000000)⟩, ⟨567, true, (9879/62500)⟩, ⟨237, true, (16083/62500)⟩, ⟨467, true, (15761/100000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨17, true, (75011/500000)⟩, ⟨16, true, (3409/12500)⟩, ⟨236, true, (142229/1000000)⟩, ⟨478, true, (109201/500000)⟩, ⟨569, true, (222999/1000000)⟩, ⟨567, true, (9879/62500)⟩, ⟨237, true, (16083/62500)⟩, ⟨467, true, (15761/100000)⟩, ⟨13, true, (356277/1000000)⟩, ⟨489, true, (49089/250000)⟩, ⟨589, true, (217933/1000000)⟩, ⟨47, true, (35647/200000)⟩, ⟨78, true, (381619/1000000)⟩, ⟨578, true, (238657/1000000)⟩, ⟨256, true, (178063/1000000)⟩, ⟨157, true, (22657/200000)⟩, ⟨137, true, (180147/1000000)⟩, ⟨346, true, (105919/1000000)⟩, ⟨136, true, (35221/200000)⟩, ⟨27, true, (116501/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨158, false, (1663213111/2500000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨389, false, (7487034536609/15687500000000)⟩, ⟨378, false, (2437320217/6250000000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨48, false, (68151/125000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (55378111113/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (13738337317/62500000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18, 19, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,3, false⟩, [29, 42, 13, 15, 64, 8, 63], ⟨37, true, (4181/12500)⟩⟩, ⟨.polynomial 53, [0, 22, 50], ⟨39, true, (264783/500000)⟩⟩, ⟨.polynomial 54, [13, 2, 48], ⟨14, true, (421257/1000000)⟩⟩, ⟨.polynomial 0, [4, 64, 46], ⟨18, true, (2867/6250)⟩⟩, ⟨.polynomial 77, [6, 18, 57], ⟨235, true, (103323/250000)⟩⟩, ⟨.polynomial 1, [11, 61, 54], ⟨239, true, (6927/15625)⟩⟩, ⟨.polynomial 59, [59, 58, 11], ⟨357, true, (5376/15625)⟩⟩, ⟨.polynomial 2, [60, 57, 11], ⟨359, true, (408999/1000000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (408999/1000000)⟩, ⟨357, true, (5376/15625)⟩, ⟨239, true, (6927/15625)⟩, ⟨235, true, (103323/250000)⟩, ⟨18, true, (2867/6250)⟩, ⟨14, true, (421257/1000000)⟩, ⟨39, true, (264783/500000)⟩, ⟨37, true, (4181/12500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [54, 15, 52], ⟨146, true, (34361/100000)⟩⟩, ⟨.polynomial 63, [55, 12, 51], ⟨148, true, (202201/500000)⟩⟩, ⟨.polynomial 78, [5, 60, 4, 63, 43], ⟨236, true, (17787/125000)⟩⟩, ⟨.polynomial 65, [8, 53, 7, 57, 41], ⟨17, true, (150103/1000000)⟩⟩, ⟨.polynomial 22, [53, 10, 24, 62, 73, 61, 43], ⟨67, true, (195677/1000000)⟩⟩, ⟨.polynomial 70, [71, 63, 39, 7, 70, 5, 47], ⟨256, true, (89099/500000)⟩⟩, ⟨.polynomial 72, [81, 34, 71, 74, 38, 23, 50], ⟨46, true, (8749/62500)⟩⟩, ⟨.polynomial 73, [81, 37, 77, 70, 34, 25, 53], ⟨257, true, (71689/500000)⟩⟩]
def state45 : List Endpoint := [⟨257, true, (71689/500000)⟩, ⟨46, true, (8749/62500)⟩, ⟨256, true, (89099/500000)⟩, ⟨67, true, (195677/1000000)⟩, ⟨17, true, (150103/1000000)⟩, ⟨236, true, (17787/125000)⟩, ⟨148, true, (202201/500000)⟩, ⟨146, true, (34361/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 74, [27, 4, 62], ⟨14, true, (210669/500000)⟩⟩, ⟨.polynomial 29, [79, 5, 32], ⟨15, true, (89097/250000)⟩⟩, ⟨.polynomial 32, [5, 79, 59], ⟨78, true, (381677/1000000)⟩⟩, ⟨.polynomial 75, [8, 5, 72], ⟨235, true, (206747/500000)⟩⟩, ⟨.polynomial 47, [1, 60], ⟨47, true, (89131/500000)⟩⟩, ⟨.polynomial 50, [13, 52], ⟨589, true, (54547/250000)⟩⟩, ⟨.polynomial 76, [12, 50], ⟨489, true, (19653/100000)⟩⟩, ⟨.polynomial 51, [5], ⟨13, true, (89097/250000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (89097/250000)⟩, ⟨489, true, (19653/100000)⟩, ⟨589, true, (54547/250000)⟩, ⟨47, true, (89131/500000)⟩, ⟨235, true, (206747/500000)⟩, ⟨78, true, (381677/1000000)⟩, ⟨15, true, (89097/250000)⟩, ⟨14, true, (210669/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 39, 12, 86, 9, 50, 15], ⟨467, true, (78813/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 47, 46, 6, 93, 84, 19], ⟨237, true, (25751/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 43, 83, 15, 10, 19, 51], ⟨567, true, (31617/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [62, 18, 45, 44, 19, 74, 72], ⟨569, true, (22321/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 43, 44, 21, 82, 76, 18], ⟨478, true, (54641/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [62, 1, 79, 82, 9, 23], ⟨236, true, (14233/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [62, 71, 81, 82, 6, 18, 26], ⟨16, true, (4264/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [61, 73, 2, 77, 14, 27], ⟨17, true, (150117/1000000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (150117/1000000)⟩, ⟨16, true, (4264/15625)⟩, ⟨236, true, (14233/100000)⟩, ⟨478, true, (54641/250000)⟩, ⟨569, true, (22321/100000)⟩, ⟨567, true, (31617/200000)⟩, ⟨237, true, (25751/100000)⟩, ⟨467, true, (78813/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨17, true, (150117/1000000)⟩, ⟨16, true, (4264/15625)⟩, ⟨236, true, (14233/100000)⟩, ⟨478, true, (54641/250000)⟩, ⟨569, true, (22321/100000)⟩, ⟨567, true, (31617/200000)⟩, ⟨237, true, (25751/100000)⟩, ⟨467, true, (78813/500000)⟩, ⟨489, true, (19653/100000)⟩, ⟨589, true, (54547/250000)⟩, ⟨47, true, (89131/500000)⟩, ⟨256, true, (89099/500000)⟩, ⟨157, true, (22657/200000)⟩, ⟨137, true, (180147/1000000)⟩, ⟨346, true, (105919/1000000)⟩, ⟨136, true, (35221/200000)⟩, ⟨27, true, (116501/1000000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨79, true, (51043/500000)⟩, ⟨789, true, (69683/500000)⟩, ⟨268, true, (100117/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨457, true, (29999/250000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨189, false, (65730504713/125000000000)⟩, ⟨148, false, (68151/125000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨234, false, (306056592207/500000000000)⟩, ⟨89, false, (25846885903059/31375000000000)⟩, ⟨15, false, (765163511/1250000000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 18, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 65, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 92, 93, 94, 97, 98, 99, 100] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 54, [10, 0, 37], ⟨14, true, (421379/1000000)⟩⟩, ⟨.polynomial 0, [2, 50, 35], ⟨18, true, (28681/62500)⟩⟩, ⟨.polynomial 77, [4, 13, 45], ⟨235, true, (51691/125000)⟩⟩, ⟨.polynomial 1, [9, 49, 43], ⟨239, true, (44351/100000)⟩⟩, ⟨.polynomial 79, [18, 46, 11], ⟨347, true, (71309/200000)⟩⟩, ⟨.polynomial 59, [48, 47, 10], ⟨357, true, (68817/200000)⟩⟩, ⟨.polynomial 2, [49, 47, 10], ⟨359, true, (40921/100000)⟩⟩, ⟨.polynomial 62, [44, 14, 42], ⟨146, true, (171813/500000)⟩⟩]
def state48 : List Endpoint := [⟨146, true, (171813/500000)⟩, ⟨359, true, (40921/100000)⟩, ⟨357, true, (68817/200000)⟩, ⟨347, true, (71309/200000)⟩, ⟨239, true, (44351/100000)⟩, ⟨235, true, (51691/125000)⟩, ⟨18, true, (28681/62500)⟩, ⟨14, true, (421379/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 63, [45, 11, 41], ⟨148, true, (101141/250000)⟩⟩, ⟨.polynomial 80, [21, 14, 44], ⟨156, true, (36437/100000)⟩⟩, ⟨.polynomial 78, [7, 51, 6, 53, 37], ⟨236, true, (71183/500000)⟩⟩, ⟨.polynomial 65, [10, 44, 9, 48, 37], ⟨17, true, (75077/500000)⟩⟩, ⟨.polynomial 72, [65, 29, 59, 60, 33, 20, 41], ⟨46, true, (14001/100000)⟩⟩, ⟨.polynomial 73, [65, 32, 63, 58, 29, 22, 44], ⟨257, true, (71707/500000)⟩⟩, ⟨.polynomial 76, [5, 39], ⟨489, true, (196609/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 27, 3, 65, 2, 38, 7], ⟨467, true, (157633/1000000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (157633/1000000)⟩, ⟨489, true, (196609/1000000)⟩, ⟨257, true, (71707/500000)⟩, ⟨46, true, (14001/100000)⟩, ⟨17, true, (75077/500000)⟩, ⟨236, true, (71183/500000)⟩, ⟨156, true, (36437/100000)⟩, ⟨148, true, (101141/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 30, 63, 5, 2, 10, 38], ⟨567, true, (79047/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 9, 32, 31, 10, 55, 53], ⟨569, true, (223303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 55, 31, 13, 11, 56, 54], ⟨579, true, (25653/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [43, 9, 34, 62, 63, 58, 10], ⟨468, true, (126957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 32, 33, 14, 64, 59, 11], ⟨478, true, (218637/1000000)⟩⟩, ⟨.polynomial 55, [71, 39, 2], ⟨59, true, (323351/1000000)⟩⟩, ⟨.polynomial 57, [69, 42, 2], ⟨248, true, (160037/500000)⟩⟩, ⟨.polynomial 2, [66, 64, 5], ⟨359, true, (409303/1000000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (409303/1000000)⟩, ⟨248, true, (160037/500000)⟩, ⟨59, true, (323351/1000000)⟩, ⟨478, true, (218637/1000000)⟩, ⟨468, true, (126957/1000000)⟩, ⟨579, true, (25653/200000)⟩, ⟨569, true, (223303/1000000)⟩, ⟨567, true, (79047/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨359, true, (409303/1000000)⟩, ⟨248, true, (160037/500000)⟩, ⟨59, true, (323351/1000000)⟩, ⟨478, true, (218637/1000000)⟩, ⟨468, true, (126957/1000000)⟩, ⟨567, true, (79047/500000)⟩, ⟨467, true, (157633/1000000)⟩, ⟨489, true, (196609/1000000)⟩, ⟨157, true, (22657/200000)⟩, ⟨136, true, (35221/200000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨26, true, (118327/1000000)⟩, ⟨135, false, (170657/200000)⟩, ⟨289, false, (2567144280821/3137500000000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (6031287763/31250000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 7, 8, 9, 36, 39, 41, 45, 48, 53, 57, 59, 60, 61, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [17, 6, 15], ⟨146, true, (343633/1000000)⟩⟩, ⟨.polynomial 63, [18, 4, 15], ⟨148, true, (404637/1000000)⟩⟩, ⟨.polynomial 80, [10, 7, 17], ⟨156, true, (364379/1000000)⟩⟩, ⟨.polynomial 72, [32, 13, 27, 28, 14, 10, 16], ⟨46, true, (140021/1000000)⟩⟩, ⟨.polynomial 28, [0, 30, 8], ⟨48, true, (179989/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [17, 2, 14, 25, 26, 23, 3], ⟨468, true, (25393/200000)⟩⟩]
def state51 : List Endpoint := [⟨468, true, (25393/200000)⟩, ⟨48, true, (179989/500000)⟩, ⟨46, true, (140021/1000000)⟩, ⟨156, true, (364379/1000000)⟩, ⟨148, true, (404637/1000000)⟩, ⟨146, true, (343633/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-179989/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-160037/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-409303/1000000),[])]
def factor7 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-404637/1000000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-25393/200000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-343633/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2]),(-1,[4])]
def factor20 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-323351/1000000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (179989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((179989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (160037/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((160037/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (409303/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((409303/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (404637/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((404637/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (25393/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((25393/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (343633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((343633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (323351/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((323351/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((134811/1000000),(31851/100000)), ((33881/250000),(15311/50000)), ((352027/500000),(412671/500000)), ((68193/100000),(821033/1000000)), ((352027/500000),(412671/500000)), ((68193/100000),(821033/1000000)), ((301149/500000),(45781/62500)), ((319257/1000000),(460997/1000000)), ((329033/1000000),(18351/40000)), ((59073/100000),(728147/1000000)), ((36729/40000),1), ((144339/500000),(41651/100000)), ((76729191/251000000),(416371/1000000)), ((912161/1000000),1)]

def box0 : Box := [((63347/500000),(20041/62500)), ((131501/1000000),(306237/1000000)), ((43119/62500),(829423/1000000)), ((328607/500000),(416943/500000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((45439/50000),1), ((144339/500000),(27193/62500)), ((76729191/251000000),(458313/1000000)), ((870211/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63347/500000)⟩, ⟨1,3,true,(40541/62500)⟩, ⟨2,0,false,(20041/62500)⟩, ⟨2,13,true,(870211/1000000)⟩, ⟨3,3,true,(328607/500000)⟩, ⟨4,10,true,(437893/500000)⟩, ⟨5,2,false,(829423/1000000)⟩, ⟨5,10,true,(45439/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63347/500000),(20041/62500)), ((131501/1000000),(306237/1000000)), ((43119/62500),(829423/1000000)), ((169801/250000),(416943/500000)), ((69793/100000),(13394/15625)), ((315543/500000),(51961/62500)), ((289189/500000),(383563/500000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((45439/50000),1), ((144339/500000),(429249/1000000)), ((76729191/251000000),(456247/1000000)), ((27223/31250),1)]
def cutGroup1 : List Cut := [⟨6,4,true,(69793/100000)⟩, ⟨6,12,false,(456247/1000000)⟩, ⟨7,4,false,(13394/15625)⟩, ⟨8,3,true,(169801/250000)⟩, ⟨8,11,false,(429249/1000000)⟩, ⟨9,5,false,(51961/62500)⟩, ⟨9,13,true,(27223/31250)⟩, ⟨10,6,false,(383563/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63347/500000),(20041/62500)), ((131501/1000000),(306237/1000000)), ((43119/62500),(829423/1000000)), ((169801/250000),(416943/500000)), ((69793/100000),(13394/15625)), ((315543/500000),(51961/62500)), ((116139/200000),(750033/1000000)), ((313381/1000000),(489669/1000000)), ((161279/500000),(12379/25000)), ((562927/1000000),(369819/500000)), ((45439/50000),1), ((144339/500000),(429249/1000000)), ((76729191/251000000),(456247/1000000)), ((27223/31250),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(489669/1000000)⟩, ⟨12,9,false,(369819/500000)⟩, ⟨13,8,false,(12379/25000)⟩, ⟨13,9,true,(562927/1000000)⟩, ⟨14,7,true,(313381/1000000)⟩, ⟨15,8,true,(161279/500000)⟩, ⟨16,6,false,(750033/1000000)⟩, ⟨17,6,true,(116139/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((33313/250000),(20041/62500)), ((131501/1000000),(306237/1000000)), ((69793/100000),(414317/500000)), ((169801/250000),(10277/12500)), ((69793/100000),(414317/500000)), ((169801/250000),(51961/62500)), ((116139/200000),(750033/1000000)), ((313381/1000000),(489669/1000000)), ((161279/500000),(12379/25000)), ((562927/1000000),(369819/500000)), ((45439/50000),1), ((144339/500000),(429249/1000000)), ((76729191/251000000),(456247/1000000)), ((27223/31250),1)]
def cutGroup3 : List Cut := [⟨18,3,false,(51961/62500)⟩, ⟨18,5,true,(169801/250000)⟩, ⟨19,2,true,(69793/100000)⟩, ⟨19,4,false,(829423/1000000)⟩, ⟨20,0,true,(33313/250000)⟩, ⟨21,2,false,(414317/500000)⟩, ⟨22,4,false,(414317/500000)⟩, ⟨23,3,false,(10277/12500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5363/40000),(64107/200000)), ((135157/1000000),(306237/1000000)), ((69793/100000),(412837/500000)), ((169801/250000),(10277/12500)), ((69793/100000),(414317/500000)), ((169801/250000),(10277/12500)), ((116139/200000),(750033/1000000)), ((313381/1000000),(489669/1000000)), ((161279/500000),(12379/25000)), ((562927/1000000),(369819/500000)), ((45439/50000),1), ((144339/500000),(429249/1000000)), ((76729191/251000000),(227609/500000)), ((109417/125000),1)]
def cutGroup4 : List Cut := [⟨24,5,false,(10277/12500)⟩, ⟨25,1,true,(33749/250000)⟩, ⟨0,0,true,(5363/40000)⟩, ⟨26,1,true,(135157/1000000)⟩, ⟨2,0,false,(64107/200000)⟩, ⟨2,13,true,(109417/125000)⟩, ⟨27,12,false,(227609/500000)⟩, ⟨5,2,false,(412837/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5363/40000),(64107/200000)), ((135157/1000000),(306237/1000000)), ((69793/100000),(412837/500000)), ((681669/1000000),(10277/12500)), ((349617/500000),(414317/500000)), ((169801/250000),(10277/12500)), ((116139/200000),(750033/1000000)), ((313381/1000000),(478527/1000000)), ((161279/500000),(12379/25000)), ((562927/1000000),(18229/25000)), ((917109/1000000),1), ((144339/500000),(417523/1000000)), ((76729191/251000000),(419331/1000000)), ((454891/500000),1)]
def cutGroup5 : List Cut := [⟨5,10,true,(917109/1000000)⟩, ⟨6,4,true,(349617/500000)⟩, ⟨6,12,false,(419331/1000000)⟩, ⟨8,3,true,(681669/1000000)⟩, ⟨8,11,false,(417523/1000000)⟩, ⟨9,13,true,(454891/500000)⟩, ⟨11,7,false,(478527/1000000)⟩, ⟨12,9,false,(18229/25000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((5363/40000),(64107/200000)), ((135157/1000000),(306237/1000000)), ((69793/100000),(412837/500000)), ((681669/1000000),(10277/12500)), ((349617/500000),(414317/500000)), ((169801/250000),(10277/12500)), ((74313/125000),(367043/500000)), ((79213/250000),(119249/250000)), ((65529/200000),(462059/1000000)), ((583381/1000000),(18229/25000)), ((917109/1000000),1), ((144339/500000),(417523/1000000)), ((76729191/251000000),(419331/1000000)), ((454891/500000),1)]
def cutGroup6 : List Cut := [⟨13,8,false,(462059/1000000)⟩, ⟨13,9,true,(583381/1000000)⟩, ⟨14,7,true,(79213/250000)⟩, ⟨28,6,true,(23263/40000)⟩, ⟨28,7,false,(119249/250000)⟩, ⟨15,8,true,(65529/200000)⟩, ⟨16,6,false,(367043/500000)⟩, ⟨17,6,true,(74313/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134681/1000000),(64107/200000)), ((33869/250000),(306237/1000000)), ((349617/500000),(412837/500000)), ((681669/1000000),(821147/1000000)), ((349617/500000),(412837/500000)), ((681669/1000000),(821147/1000000)), ((74313/125000),(367043/500000)), ((79213/250000),(119249/250000)), ((65529/200000),(462059/1000000)), ((291927/500000),(18229/25000)), ((917109/1000000),1), ((144339/500000),(417523/1000000)), ((76729191/251000000),(419331/1000000)), ((454891/500000),1)]
def cutGroup7 : List Cut := [⟨29,9,true,(291927/500000)⟩, ⟨18,5,true,(681669/1000000)⟩, ⟨19,2,true,(349617/500000)⟩, ⟨19,4,false,(412837/500000)⟩, ⟨20,0,true,(134681/1000000)⟩, ⟨23,3,false,(821147/1000000)⟩, ⟨24,5,false,(821147/1000000)⟩, ⟨25,1,true,(33869/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134743/1000000),(31851/100000)), ((2117/15625),(15311/50000)), ((349617/500000),(412671/500000)), ((681669/1000000),(821147/1000000)), ((352027/500000),(412837/500000)), ((681669/1000000),(821147/1000000)), ((74313/125000),(367043/500000)), ((79213/250000),(119249/250000)), ((65529/200000),(462059/1000000)), ((291927/500000),(18229/25000)), ((36729/40000),1), ((144339/500000),(417523/1000000)), ((76729191/251000000),(416371/1000000)), ((454891/500000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(134743/1000000)⟩, ⟨26,1,true,(2117/15625)⟩, ⟨2,0,false,(31851/100000)⟩, ⟨4,1,false,(15311/50000)⟩, ⟨5,2,false,(412671/500000)⟩, ⟨5,10,true,(36729/40000)⟩, ⟨6,4,true,(352027/500000)⟩, ⟨6,12,false,(416371/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((134743/1000000),(31851/100000)), ((2117/15625),(15311/50000)), ((349617/500000),(412671/500000)), ((68193/100000),(821147/1000000)), ((352027/500000),(412837/500000)), ((681669/1000000),(821147/1000000)), ((74313/125000),(367043/500000)), ((319257/1000000),(460997/1000000)), ((65529/200000),(18351/40000)), ((59073/100000),(728147/1000000)), ((36729/40000),1), ((144339/500000),(41651/100000)), ((76729191/251000000),(416371/1000000)), ((912161/1000000),1)]
def cutGroup9 : List Cut := [⟨8,3,true,(68193/100000)⟩, ⟨8,11,false,(41651/100000)⟩, ⟨9,13,true,(912161/1000000)⟩, ⟨12,9,false,(728147/1000000)⟩, ⟨13,8,false,(18351/40000)⟩, ⟨13,9,true,(59073/100000)⟩, ⟨14,7,true,(319257/1000000)⟩, ⟨28,7,false,(460997/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((134811/1000000),(31851/100000)), ((2117/15625),(15311/50000)), ((352027/500000),(412671/500000)), ((68193/100000),(821033/1000000)), ((352027/500000),(412671/500000)), ((68193/100000),(821147/1000000)), ((301149/500000),(45781/62500)), ((319257/1000000),(460997/1000000)), ((329033/1000000),(18351/40000)), ((59073/100000),(728147/1000000)), ((36729/40000),1), ((144339/500000),(41651/100000)), ((76729191/251000000),(416371/1000000)), ((912161/1000000),1)]
def cutGroup10 : List Cut := [⟨15,8,true,(329033/1000000)⟩, ⟨16,6,false,(45781/62500)⟩, ⟨17,6,true,(301149/500000)⟩, ⟨18,5,true,(68193/100000)⟩, ⟨19,2,true,(352027/500000)⟩, ⟨19,4,false,(412671/500000)⟩, ⟨20,0,true,(134811/1000000)⟩, ⟨23,3,false,(821033/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,5,false,(821033/1000000)⟩, ⟨25,1,true,(33881/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_bounds p hbox hs hstate51


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-96181932159/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-29645788071/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-1667000427/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-298227355321/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-409998519/2000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-245272169197/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-28382157683/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-125967269/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-7491683727/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19645020969/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1237965437/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-219291524011/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1489945153/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-245279/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((92477145453/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((4162252033923/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-190530619281/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-5805506509293/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-95207391189/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-201340872573/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((85189313067/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb22 := (Bracket.fact (8,1,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (120452182123/250000000000)⟩, ⟨169, false, (383991522403/1000000000000)⟩, ⟨159, false, (4148639523357/25100000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨139, false, (54645240597/100000000000)⟩, ⟨138, false, (268113481879/500000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨289, false, (102326634357887/125500000000000)⟩, ⟨269, false, (136203654071581/251000000000000)⟩, ⟨128, false, (191552606237/250000000000)⟩, ⟨259, false, (130431651/251000000)⟩, ⟨248, false, (23010406049/50000000000)⟩, ⟨124, false, (821033/1000000)⟩, ⟨239, false, (344909/500000)⟩, ⟨237, false, (251144453623/500000000000)⟩, ⟨235, false, (344909/500000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨89, false, (205356348568403/251000000000000)⟩, ⟨78, false, (542708679389/1000000000000)⟩, ⟨69, false, (72459112777279/125500000000000)⟩, ⟨18, false, (343111/500000)⟩, ⟨59, false, (112848029697039/251000000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨48, false, (106471/200000)⟩, ⟨14, false, (343111/500000)⟩, ⟨34, false, (366631668933/500000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (29224770953/200000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (449138009817/1000000000000)⟩, ⟨478, true, (272388119/2000000000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (113084697563/1000000000000)⟩, ⟨456, true, (13844694507/125000000000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (15820223027043/50200000000000)⟩, ⟨138, true, (150798891033/500000000000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨349, true, (27387863123/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (6841745781/20000000000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (1489945153/5000000000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨128, true, (50574354681/100000000000)⟩, ⟨126, true, (7491683727/25000000000)⟩, ⟨249, true, (542401452597/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨237, true, (11750623941/50000000000)⟩, ⟨235, true, (198917/500000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (298227355321/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (1394246129661/12550000000000)⟩, ⟨16, true, (5472178479/25000000000)⟩, ⟨58, true, (2179510557/4000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (18171/50000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨39, true, (16168445909383/31375000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨29, true, (36786683899301/251000000000000)⟩, ⟨28, true, (144639501783/1000000000000)⟩, ⟨27, true, (106145234319/1000000000000)⟩, ⟨26, true, (53096627691/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (120452182123/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((120452182123/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (383991522403/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((383991522403/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (4148639523357/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((4148639523357/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (106471/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((106471/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (11592859907313/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((11592859907313/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (92923047193/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((92923047193/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (54645240597/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((54645240597/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (268113481879/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((268113481879/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (130431651/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((130431651/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (412671/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((412671/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (156376191638979/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((156376191638979/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (821033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((821033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (102326634357887/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((102326634357887/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (136203654071581/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((136203654071581/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (191552606237/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((191552606237/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (130431651/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((130431651/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (23010406049/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((23010406049/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (821033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((821033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (344909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((344909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (251144453623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((251144453623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (344909/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((344909/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (283181670997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((283181670997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (205356348568403/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((205356348568403/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (542708679389/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((542708679389/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (72459112777279/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((72459112777279/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (343111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((343111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (112848029697039/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((112848029697039/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (141591959481/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((141591959481/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (106471/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((106471/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (343111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((343111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (366631668933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((366631668933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (29224770953/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-29224770953/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (449138009817/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-449138009817/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (272388119/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-272388119/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (113084697563/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-113084697563/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (13844694507/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-13844694507/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (178967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-178967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (15820223027043/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-15820223027043/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,8) false (150798891033/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-150798891033/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (352027/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-352027/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (27387863123/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-27387863123/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (6841745781/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-6841745781/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (87329/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-87329/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,7,8) false (1489945153/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
              [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1489945153/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (30077797777837/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-30077797777837/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (50574354681/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-50574354681/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (7491683727/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-7491683727/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (542401452597/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-542401452597/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (68193/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-68193/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (133781853487/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-133781853487/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (11750623941/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-11750623941/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (198917/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-198917/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (298227355321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-298227355321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,9) false (1394246129661/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 9 true
              [(-1,[5, 12]), (1,[0, 12])] ((-1394246129661/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (5472178479/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-5472178479/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (2179510557/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2179510557/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (18171/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-18171/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (133368331067/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-133368331067/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (16168445909383/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-16168445909383/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (352027/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-352027/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (36786683899301/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-36786683899301/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (144639501783/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-144639501783/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (106145234319/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-106145234319/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (53096627691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-53096627691/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (21216809783/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-21216809783/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (52239688839/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-52239688839/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,5,6,9⟩
def clause : Clause := [[(-1,[235, 369]), (1,[236, 359]), (-1,[239, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [[(-1,[345, 369]), (1,[346, 359]), (-1,[349, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(1,[237, 789]), (-1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (1,[256, 34]), (-1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 1 6 7 9
def clause : Clause := [[(-1,[167, 89]), (-1,[679, 18]), (-1,[179, 68]), (1,[169, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (1,[569, 234]), (-1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 4 5 7
def clause : Clause := [[(-1,[45, 279]), (-1,[457, 29]), (-1,[57, 249]), (1,[47, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 3 6 7 8
def clause : Clause := [[(-1,[367, 289]), (-1,[678, 239]), (1,[378, 269]), (-1,[368, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 4 6 7 8
def clause : Clause := [[(1,[467, 389]), (-1,[678, 349]), (-1,[478, 369]), (-1,[468, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 9 3 4 1 7
def clause : Clause := [[(1,[134, 579]), (-1,[147, 359]), (-1,[137, 459]), (-1,[347, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (-1,[456, 239]), (1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C56.terms (by simpa [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 78, 36], ⟨18, true, (404887/1000000)⟩⟩, ⟨.polynomial 0, [26, 79, 37], ⟨16, false, (250111/500000)⟩⟩, ⟨.polynomial 1, [76, 67, 51], ⟨239, true, (105253/250000)⟩⟩, ⟨.polynomial 2, [60, 54, 41], ⟨359, true, (332123/1000000)⟩⟩, ⟨.polynomial 3, [47, 45, 38], ⟨148, true, (161097/500000)⟩⟩, ⟨.polynomial 4, [91, 56, 90, 62, 13], ⟨36, true, (218229/1000000)⟩⟩, ⟨.polynomial 5, [81, 57, 3, 63, 14], ⟨236, true, (73273/500000)⟩⟩, ⟨.polynomial 6, [70, 58, 66, 64, 15], ⟨346, true, (54841/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (54841/500000)⟩, ⟨236, true, (73273/500000)⟩, ⟨36, true, (218229/1000000)⟩, ⟨148, true, (161097/500000)⟩, ⟨359, true, (332123/1000000)⟩, ⟨239, true, (105253/250000)⟩, ⟨16, false, (250111/500000)⟩, ⟨18, true, (404887/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 59, 65, 62, 16], ⟨136, true, (182403/1000000)⟩⟩, ⟨.polynomial 8, [92, 43, 8, 52, 12], ⟨17, true, (134219/1000000)⟩⟩, ⟨.polynomial 9, [82, 44, 78, 53, 13], ⟨127, true, (207481/1000000)⟩⟩, ⟨.polynomial 10, [73, 45, 66, 54, 14], ⟨137, true, (86963/500000)⟩⟩, ⟨.polynomial 11, [60, 46, 55, 52, 15], ⟨157, true, (109727/1000000)⟩⟩, ⟨.polynomial 12, [91, 48, 90, 49, 11], ⟨689, true, (26829/250000)⟩⟩, ⟨.polynomial 13, [80, 63, 79, 64, 33], ⟨789, true, (10683/100000)⟩⟩, ⟨.polynomial 14, [103, 1, 93, 79, 37], ⟨268, true, (97859/1000000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (97859/1000000)⟩, ⟨789, true, (10683/100000)⟩, ⟨689, true, (26829/250000)⟩, ⟨157, true, (109727/1000000)⟩, ⟨137, true, (86963/500000)⟩, ⟨127, true, (207481/1000000)⟩, ⟨17, true, (134219/1000000)⟩, ⟨136, true, (182403/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [94, 1, 92, 48, 39], ⟨689, true, (8577/62500)⟩⟩, ⟨.polynomial 16, [104, 2, 93, 82, 29], ⟨79, true, (98361/1000000)⟩⟩, ⟨.polynomial 17, [83, 1, 82, 49, 31], ⟨789, true, (142459/1000000)⟩⟩, ⟨.polynomial 18, [92, 13, 66, 113, 90, 105, 49], ⟨256, true, (182973/1000000)⟩⟩, ⟨.polynomial 19, [69, 112, 85, 106, 17, 102, 46], ⟨237, true, (276611/1000000)⟩⟩, ⟨.polynomial 20, [64, 102, 55, 105, 16, 103, 48], ⟨478, true, (2909/15625)⟩⟩, ⟨.polynomial 21, [59, 98, 53, 21, 55, 100, 23], ⟨78, true, (144333/500000)⟩⟩, ⟨.polynomial 22, [59, 116, 101, 95, 22, 94, 39], ⟨16, true, (261853/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (261853/1000000)⟩, ⟨78, true, (144333/500000)⟩, ⟨478, true, (2909/15625)⟩, ⟨237, true, (276611/1000000)⟩, ⟨256, true, (182973/1000000)⟩, ⟨789, true, (142459/1000000)⟩, ⟨79, true, (98361/1000000)⟩, ⟨689, true, (8577/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [81, 94, 75, 97, 20, 95, 45], ⟨569, true, (187537/1000000)⟩⟩, ⟨.polynomial 24, [109, 90, 71, 112, 107, 95, 40], ⟨47, true, (176703/1000000)⟩⟩, ⟨.polynomial 25, [79, 90, 58, 23, 78, 91, 31], ⟨269, true, (302253/1000000)⟩⟩, ⟨.polynomial 26, [120, 84, 98, 113, 117, 90, 47], ⟨46, true, (74989/500000)⟩⟩, ⟨.polynomial 27, [60, 113, 5, 79, 106, 77, 32], ⟨67, true, (36123/200000)⟩⟩, ⟨.polynomial 28, [61, 88, 7, 80, 71, 78, 33], ⟨467, true, (144449/1000000)⟩⟩, ⟨.polynomial 29, [122, 73, 112, 102, 119, 78, 59], ⟨257, true, (29771/200000)⟩⟩, ⟨.polynomial 30, [74, 27, 19, 75, 92, 70, 42], ⟨579, true, (9607/100000)⟩⟩]
def state3 : List Endpoint := [⟨579, true, (9607/100000)⟩, ⟨257, true, (29771/200000)⟩, ⟨467, true, (144449/1000000)⟩, ⟨67, true, (36123/200000)⟩, ⟨46, true, (74989/500000)⟩, ⟨269, true, (302253/1000000)⟩, ⟨47, true, (176703/1000000)⟩, ⟨569, true, (187537/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨579, true, (9607/100000)⟩, ⟨257, true, (29771/200000)⟩, ⟨467, true, (144449/1000000)⟩, ⟨67, true, (36123/200000)⟩, ⟨46, true, (74989/500000)⟩, ⟨269, true, (302253/1000000)⟩, ⟨47, true, (176703/1000000)⟩, ⟨569, true, (187537/1000000)⟩, ⟨16, true, (261853/1000000)⟩, ⟨478, true, (2909/15625)⟩, ⟨237, true, (276611/1000000)⟩, ⟨256, true, (182973/1000000)⟩, ⟨789, true, (142459/1000000)⟩, ⟨79, true, (98361/1000000)⟩, ⟨268, true, (97859/1000000)⟩, ⟨157, true, (109727/1000000)⟩, ⟨137, true, (86963/500000)⟩, ⟨127, true, (207481/1000000)⟩, ⟨17, true, (134219/1000000)⟩, ⟨136, true, (182403/1000000)⟩, ⟨346, true, (54841/500000)⟩, ⟨236, true, (73273/500000)⟩, ⟨36, true, (218229/1000000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨159, false, (4148639523357/25100000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨139, false, (54645240597/100000000000)⟩, ⟨138, false, (268113481879/500000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨289, false, (102326634357887/125500000000000)⟩, ⟨128, false, (191552606237/250000000000)⟩, ⟨259, false, (130431651/251000000)⟩, ⟨124, false, (821033/1000000)⟩, ⟨239, false, (344909/500000)⟩, ⟨235, false, (344909/500000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨89, false, (205356348568403/251000000000000)⟩, ⟨78, false, (542708679389/1000000000000)⟩, ⟨69, false, (72459112777279/125500000000000)⟩, ⟨18, false, (343111/500000)⟩, ⟨59, false, (112848029697039/251000000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨48, false, (106471/200000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (449138009817/1000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (13844694507/125000000000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨128, true, (50574354681/100000000000)⟩, ⟨126, true, (7491683727/25000000000)⟩, ⟨249, true, (542401452597/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (1394246129661/12550000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨29, true, (36786683899301/251000000000000)⟩, ⟨28, true, (144639501783/1000000000000)⟩, ⟨26, true, (53096627691/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 26, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 79, 80, 81, 83, 84, 85, 88, 89, 90, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 108, 110, 111, 114, 116, 118, 119, 120, 122, 123, 124, 125, 126] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [49, 76, 74, 54, 5, 52, 23], ⟨267, true, (21739/125000)⟩⟩, ⟨.polynomial 32, [69, 53, 67, 58, 68, 55, 30], ⟨567, true, (142413/1000000)⟩⟩, ⟨.polynomial 33, [8, 20, 60], ⟨14, true, (201961/500000)⟩⟩, ⟨.polynomial 34, [88, 21, 18], ⟨15, true, (168473/500000)⟩⟩, ⟨.polynomial 35, [89, 17, 4], ⟨59, true, (287431/1000000)⟩⟩, ⟨.polynomial 36, [13, 88, 59], ⟨18, true, (447853/1000000)⟩⟩, ⟨.polynomial 37, [9, 89, 56], ⟨78, true, (73323/200000)⟩⟩, ⟨.polynomial 38, [10, 20, 56], ⟨69, true, (46497/125000)⟩⟩]
def state4 : List Endpoint := [⟨69, true, (46497/125000)⟩, ⟨78, true, (73323/200000)⟩, ⟨18, true, (447853/1000000)⟩, ⟨59, true, (287431/1000000)⟩, ⟨15, true, (168473/500000)⟩, ⟨14, true, (201961/500000)⟩, ⟨567, true, (142413/1000000)⟩, ⟨267, true, (21739/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [29, 87, 28], ⟨234, true, (87307/250000)⟩⟩, ⟨.polynomial 40, [30, 20, 77], ⟨235, true, (422519/1000000)⟩⟩, ⟨.polynomial 41, [20, 84, 73], ⟨239, true, (462611/1000000)⟩⟩, ⟨.polynomial 42, [12, 85, 11], ⟨259, true, (13517/40000)⟩⟩, ⟨.polynomial 43, [11, 26, 62], ⟨278, true, (364771/1000000)⟩⟩, ⟨.polynomial 44, [12, 87, 62], ⟨269, true, (44989/125000)⟩⟩, ⟨.polynomial 45, [34, 80, 16], ⟨347, true, (347131/1000000)⟩⟩, ⟨.polynomial 46, [83, 81, 13], ⟨357, true, (328413/1000000)⟩⟩]
def state5 : List Endpoint := [⟨357, true, (328413/1000000)⟩, ⟨347, true, (347131/1000000)⟩, ⟨269, true, (44989/125000)⟩, ⟨278, true, (364771/1000000)⟩, ⟨259, true, (13517/40000)⟩, ⟨239, true, (462611/1000000)⟩, ⟨235, true, (422519/1000000)⟩, ⟨234, true, (87307/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [84, 80, 23], ⟨359, true, (373537/1000000)⟩⟩, ⟨.polynomial 48, [36, 82, 71], ⟨138, true, (368403/1000000)⟩⟩, ⟨.polynomial 49, [34, 81, 69], ⟨139, true, (179963/500000)⟩⟩, ⟨.polynomial 50, [77, 21, 74], ⟨146, true, (330449/1000000)⟩⟩, ⟨.polynomial 51, [78, 29, 72], ⟨148, true, (23261/62500)⟩⟩, ⟨.polynomial 52, [73, 72, 33], ⟨189, true, (328459/1000000)⟩⟩, ⟨.polynomial 53, [5, 48], ⟨589, true, (204891/1000000)⟩⟩, ⟨.polynomial 54, [2, 46], ⟨489, true, (196889/1000000)⟩⟩]
def state6 : List Endpoint := [⟨489, true, (196889/1000000)⟩, ⟨589, true, (204891/1000000)⟩, ⟨189, true, (328459/1000000)⟩, ⟨148, true, (23261/62500)⟩, ⟨146, true, (330449/1000000)⟩, ⟨139, true, (179963/500000)⟩, ⟨138, true, (368403/1000000)⟩, ⟨359, true, (373537/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [2, 49], ⟨149, true, (157533/1000000)⟩⟩, ⟨.polynomial 56, [16], ⟨123, true, (87307/250000)⟩⟩, ⟨.polynomial 57, [22], ⟨13, true, (168473/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 85, 45, 33, 22, 86, 83], ⟨579, true, (2387/20000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 43, 46, 113, 121, 109, 108], ⟨247, true, (30051/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 44, 47, 114, 33, 90, 9], ⟨467, true, (15443/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 2, 43, 115, 120, 41, 16], ⟨267, true, (175473/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [75, 85, 114, 39, 119, 106, 65], ⟨269, false, (542009/1000000)⟩⟩]
def state7 : List Endpoint := [⟨269, false, (542009/1000000)⟩, ⟨267, true, (175473/1000000)⟩, ⟨467, true, (15443/100000)⟩, ⟨247, true, (30051/100000)⟩, ⟨579, true, (2387/20000)⟩, ⟨13, true, (168473/500000)⟩, ⟨123, true, (87307/250000)⟩, ⟨149, true, (157533/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [76, 86, 115, 40, 118, 94, 92], ⟨456, true, (32049/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [76, 82, 46, 36, 119, 0, 92], ⟨457, true, (126981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [76, 84, 117, 37, 120, 0, 94], ⟨456, true, (25719/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [77, 85, 118, 38, 117, 47], ⟨689, true, (143337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [77, 0, 28, 119, 125, 109], ⟨268, true, (104227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [77, 57, 116, 58, 38, 21, 3], ⟨567, true, (164293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 96, 55, 9, 26, 97, 94], ⟨579, true, (120743/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 0,1, true⟩, [75, 0, 113, 40, 130, 35, 123], ⟨17, true, (141841/1000000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (141841/1000000)⟩, ⟨579, true, (120743/1000000)⟩, ⟨567, true, (164293/1000000)⟩, ⟨268, true, (104227/1000000)⟩, ⟨689, true, (143337/1000000)⟩, ⟨456, true, (25719/200000)⟩, ⟨457, true, (126981/1000000)⟩, ⟨456, true, (32049/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (141841/1000000)⟩, ⟨567, true, (164293/1000000)⟩, ⟨268, true, (104227/1000000)⟩, ⟨689, true, (143337/1000000)⟩, ⟨456, true, (25719/200000)⟩, ⟨269, false, (542009/1000000)⟩, ⟨267, true, (175473/1000000)⟩, ⟨467, true, (15443/100000)⟩, ⟨13, true, (168473/500000)⟩, ⟨123, true, (87307/250000)⟩, ⟨149, true, (157533/1000000)⟩, ⟨489, true, (196889/1000000)⟩, ⟨589, true, (204891/1000000)⟩, ⟨148, true, (23261/62500)⟩, ⟨146, true, (330449/1000000)⟩, ⟨139, true, (179963/500000)⟩, ⟨138, true, (368403/1000000)⟩, ⟨359, true, (373537/1000000)⟩, ⟨357, true, (328413/1000000)⟩, ⟨347, true, (347131/1000000)⟩, ⟨278, true, (364771/1000000)⟩, ⟨239, true, (462611/1000000)⟩, ⟨235, true, (422519/1000000)⟩, ⟨78, true, (73323/200000)⟩, ⟨18, true, (447853/1000000)⟩, ⟨14, true, (201961/500000)⟩, ⟨47, true, (176703/1000000)⟩, ⟨256, true, (182973/1000000)⟩, ⟨137, true, (86963/500000)⟩, ⟨136, true, (182403/1000000)⟩, ⟨346, true, (54841/500000)⟩, ⟨36, true, (218229/1000000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨159, false, (4148639523357/25100000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨139, false, (54645240597/100000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨289, false, (102326634357887/125500000000000)⟩, ⟨128, false, (191552606237/250000000000)⟩, ⟨259, false, (130431651/251000000)⟩, ⟨239, false, (344909/500000)⟩, ⟨235, false, (344909/500000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨89, false, (205356348568403/251000000000000)⟩, ⟨18, false, (343111/500000)⟩, ⟨59, false, (112848029697039/251000000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨48, false, (106471/200000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨126, true, (7491683727/25000000000)⟩, ⟨249, true, (542401452597/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨29, true, (36786683899301/251000000000000)⟩, ⟨28, true, (144639501783/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 3, 4, 5, 8, 9, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 33, 34, 37, 46, 51, 56, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 131, 132, 133, 134] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 4,9, false⟩, [43, 59, 2, 78, 79, 10, 11], ⟨469, true, (219639/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 55, 77, 7, 83, 5, 64], ⟨457, true, (129059/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [7, 56, 78, 8, 77, 5], ⟨789, true, (143673/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [45, 0, 79, 23, 91, 86], ⟨79, true, (104983/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 18, 33, 34, 21, 67, 65], ⟨569, true, (20591/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 67, 33, 24, 76, 70], ⟨157, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 68, 34, 25, 23, 69, 67], ⟨579, true, (15597/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [47, 6, 74, 37, 16, 88, 84], ⟨126, true, (344309/1000000)⟩⟩]
def state9 : List Endpoint := [⟨126, true, (344309/1000000)⟩, ⟨579, true, (15597/125000)⟩, ⟨157, true, (117661/1000000)⟩, ⟨569, true, (20591/100000)⟩, ⟨79, true, (104983/1000000)⟩, ⟨789, true, (143673/1000000)⟩, ⟨457, true, (129059/1000000)⟩, ⟨469, true, (219639/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 2, 36, 26, 80, 72, 21], ⟨478, true, (204087/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,2, false⟩, [47, 4, 76, 79, 102, 100, 97], ⟨26, true, (15489/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [48, 5, 77, 80, 32, 31], ⟨236, true, (158409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,9, false⟩, [49, 6, 78, 81, 56, 55], ⟨269, false, (535909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [50, 7, 79, 82, 83, 27], ⟨136, true, (190417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [51, 8, 80, 83, 52, 74], ⟨156, false, (1604/3125)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 1,9, false⟩, [52, 9, 81, 84, 51, 47], ⟨169, false, (380439/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [51, 70, 83, 84, 23, 15, 39], ⟨16, true, (267223/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (267223/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨136, true, (190417/1000000)⟩, ⟨269, false, (535909/1000000)⟩, ⟨236, true, (158409/1000000)⟩, ⟨26, true, (15489/125000)⟩, ⟨478, true, (204087/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [52, 71, 84, 85, 33, 9, 28], ⟨569, true, (207063/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [51, 74, 8, 79, 109, 107, 106], ⟨27, true, (61139/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [52, 75, 9, 80, 43, 42], ⟨17, true, (148801/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,8, true⟩, [53, 76, 10, 81, 71, 68], ⟨78, false, (539463/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [54, 77, 11, 82, 93, 36], ⟨137, true, (46399/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [7, 81, 22, 15, 108, 29, 52], ⟨37, true, (344253/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [7, 76, 78, 82, 31, 11, 43], ⟨237, true, (279419/1000000)⟩⟩, ⟨.polynomial 58, [1, 19, 89], ⟨39, true, (135559/250000)⟩⟩]
def state11 : List Endpoint := [⟨39, true, (135559/250000)⟩, ⟨237, true, (279419/1000000)⟩, ⟨37, true, (344253/1000000)⟩, ⟨137, true, (46399/250000)⟩, ⟨78, false, (539463/1000000)⟩, ⟨17, true, (148801/1000000)⟩, ⟨27, true, (61139/500000)⟩, ⟨569, true, (207063/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨39, true, (135559/250000)⟩, ⟨237, true, (279419/1000000)⟩, ⟨137, true, (46399/250000)⟩, ⟨78, false, (539463/1000000)⟩, ⟨17, true, (148801/1000000)⟩, ⟨27, true, (61139/500000)⟩, ⟨569, true, (207063/1000000)⟩, ⟨16, true, (267223/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨136, true, (190417/1000000)⟩, ⟨269, false, (535909/1000000)⟩, ⟨236, true, (158409/1000000)⟩, ⟨26, true, (15489/125000)⟩, ⟨478, true, (204087/1000000)⟩, ⟨126, true, (344309/1000000)⟩, ⟨579, true, (15597/125000)⟩, ⟨79, true, (104983/1000000)⟩, ⟨789, true, (143673/1000000)⟩, ⟨457, true, (129059/1000000)⟩, ⟨567, true, (164293/1000000)⟩, ⟨268, true, (104227/1000000)⟩, ⟨456, true, (25719/200000)⟩, ⟨267, true, (175473/1000000)⟩, ⟨467, true, (15443/100000)⟩, ⟨13, true, (168473/500000)⟩, ⟨123, true, (87307/250000)⟩, ⟨78, true, (73323/200000)⟩, ⟨47, true, (176703/1000000)⟩, ⟨256, true, (182973/1000000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨289, false, (102326634357887/125500000000000)⟩, ⟨235, false, (344909/500000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨89, false, (205356348568403/251000000000000)⟩, ⟨59, false, (112848029697039/251000000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨29, true, (36786683899301/251000000000000)⟩, ⟨28, true, (144639501783/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩]
theorem retainChecked12 : references state11 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 25, 26, 28, 30, 31, 32, 33, 47, 50, 51, 56, 58, 59, 60, 62, 63, 64, 65, 66, 70, 71, 72, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [28, 4, 53], ⟨14, true, (52313/125000)⟩⟩, ⟨.polynomial 0, [8, 74, 51], ⟨18, true, (453223/1000000)⟩⟩, ⟨.polynomial 60, [14, 31, 63], ⟨235, true, (217191/500000)⟩⟩, ⟨.polynomial 1, [4, 70, 60], ⟨239, true, (465419/1000000)⟩⟩, ⟨.polynomial 61, [19, 25, 54], ⟨128, true, (16923/31250)⟩⟩, ⟨.polynomial 62, [28, 72, 50], ⟨269, true, (361473/1000000)⟩⟩, ⟨.polynomial 63, [67, 66, 26], ⟨357, true, (350293/1000000)⟩⟩, ⟨.polynomial 2, [68, 65, 13], ⟨359, true, (393063/1000000)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (393063/1000000)⟩, ⟨357, true, (350293/1000000)⟩, ⟨269, true, (361473/1000000)⟩, ⟨128, true, (16923/31250)⟩, ⟨239, true, (465419/1000000)⟩, ⟨235, true, (217191/500000)⟩, ⟨18, true, (453223/1000000)⟩, ⟨14, true, (52313/125000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [18, 67, 58], ⟨138, true, (376417/1000000)⟩⟩, ⟨.polynomial 65, [11, 66, 56], ⟨139, true, (92899/250000)⟩⟩, ⟨.polynomial 66, [63, 34, 61], ⟨146, true, (34043/100000)⟩⟩, ⟨.polynomial 3, [64, 25, 59], ⟨148, true, (390087/1000000)⟩⟩, ⟨.polynomial 4, [88, 70, 12, 73, 46], ⟨36, true, (44609/200000)⟩⟩, ⟨.polynomial 5, [10, 71, 9, 74, 47], ⟨236, true, (80517/500000)⟩⟩, ⟨.polynomial 67, [79, 24, 78, 75, 49], ⟨346, true, (3703/31250)⟩⟩, ⟨.polynomial 7, [77, 73, 76, 5, 49], ⟨136, true, (96253/500000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (96253/500000)⟩, ⟨346, true, (3703/31250)⟩, ⟨236, true, (80517/500000)⟩, ⟨36, true, (44609/200000)⟩, ⟨148, true, (390087/1000000)⟩, ⟨146, true, (34043/100000)⟩, ⟨139, true, (92899/250000)⟩, ⟨138, true, (376417/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 8, [15, 64, 14, 69, 47], ⟨17, true, (76143/500000)⟩⟩, ⟨.polynomial 68, [79, 70, 19, 73, 54], ⟨157, true, (24041/200000)⟩⟩, ⟨.polynomial 10, [82, 66, 9, 71, 49], ⟨137, true, (46749/250000)⟩⟩, ⟨.polynomial 69, [75, 68, 8, 71, 28], ⟨149, true, (158961/1000000)⟩⟩, ⟨.polynomial 15, [93, 38, 92, 66, 23], ⟨689, true, (144409/1000000)⟩⟩, ⟨.polynomial 17, [88, 0, 87, 66, 32], ⟨789, true, (72747/500000)⟩⟩, ⟨.polynomial 19, [79, 102, 89, 98, 18, 96, 64], ⟨237, true, (285797/1000000)⟩⟩, ⟨.polynomial 26, [104, 84, 92, 99, 36, 88, 62], ⟨46, true, (4827/31250)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (4827/31250)⟩, ⟨237, true, (285797/1000000)⟩, ⟨789, true, (72747/500000)⟩, ⟨689, true, (144409/1000000)⟩, ⟨149, true, (158961/1000000)⟩, ⟨137, true, (46749/250000)⟩, ⟨157, true, (24041/200000)⟩, ⟨17, true, (76143/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [13, 16, 73, 89, 4, 85, 59], ⟨469, true, (5977/25000)⟩⟩, ⟨.polynomial 71, [100, 6, 44, 50, 99, 89, 60], ⟨47, true, (95661/500000)⟩⟩, ⟨.polynomial 72, [97, 10, 48, 52, 95, 88, 63], ⟨256, true, (98591/500000)⟩⟩, ⟨.polynomial 73, [77, 27, 100, 17, 25, 85, 59], ⟨16, true, (55053/200000)⟩⟩, ⟨.polynomial 27, [74, 28, 55, 86, 101, 85, 60], ⟨67, true, (201729/1000000)⟩⟩, ⟨.polynomial 29, [109, 82, 103, 99, 34, 85, 73], ⟨257, true, (76531/500000)⟩⟩, ⟨.polynomial 31, [75, 25, 97, 80, 24, 78, 60], ⟨267, true, (48063/250000)⟩⟩, ⟨.polynomial 33, [5, 14, 84], ⟨14, true, (6822/15625)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (6822/15625)⟩, ⟨267, true, (48063/250000)⟩, ⟨257, true, (76531/500000)⟩, ⟨67, true, (201729/1000000)⟩, ⟨16, true, (55053/200000)⟩, ⟨256, true, (98591/500000)⟩, ⟨47, true, (95661/500000)⟩, ⟨469, true, (5977/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [106, 15, 14], ⟨15, true, (365491/1000000)⟩⟩, ⟨.polynomial 36, [5, 106, 83], ⟨18, true, (92253/200000)⟩⟩, ⟨.polynomial 37, [5, 107, 80], ⟨78, true, (387729/1000000)⟩⟩, ⟨.polynomial 38, [6, 52, 80], ⟨69, true, (12491/31250)⟩⟩, ⟨.polynomial 39, [22, 105, 21], ⟨234, true, (37253/100000)⟩⟩, ⟨.polynomial 40, [23, 10, 98], ⟨235, true, (28201/62500)⟩⟩, ⟨.polynomial 41, [15, 105, 95], ⟨239, true, (471797/1000000)⟩⟩, ⟨.polynomial 43, [8, 60, 85], ⟨278, true, (389479/1000000)⟩⟩]
def state16 : List Endpoint := [⟨278, true, (389479/1000000)⟩, ⟨239, true, (471797/1000000)⟩, ⟨235, true, (28201/62500)⟩, ⟨234, true, (37253/100000)⟩, ⟨69, true, (12491/31250)⟩, ⟨78, true, (387729/1000000)⟩, ⟨18, true, (92253/200000)⟩, ⟨15, true, (365491/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨278, true, (389479/1000000)⟩, ⟨239, true, (471797/1000000)⟩, ⟨235, true, (28201/62500)⟩, ⟨234, true, (37253/100000)⟩, ⟨69, true, (12491/31250)⟩, ⟨78, true, (387729/1000000)⟩, ⟨18, true, (92253/200000)⟩, ⟨15, true, (365491/1000000)⟩, ⟨14, true, (6822/15625)⟩, ⟨267, true, (48063/250000)⟩, ⟨257, true, (76531/500000)⟩, ⟨67, true, (201729/1000000)⟩, ⟨256, true, (98591/500000)⟩, ⟨47, true, (95661/500000)⟩, ⟨469, true, (5977/25000)⟩, ⟨46, true, (4827/31250)⟩, ⟨789, true, (72747/500000)⟩, ⟨137, true, (46749/250000)⟩, ⟨157, true, (24041/200000)⟩, ⟨17, true, (76143/500000)⟩, ⟨136, true, (96253/500000)⟩, ⟨346, true, (3703/31250)⟩, ⟨236, true, (80517/500000)⟩, ⟨36, true, (44609/200000)⟩, ⟨148, true, (390087/1000000)⟩, ⟨146, true, (34043/100000)⟩, ⟨359, true, (393063/1000000)⟩, ⟨357, true, (350293/1000000)⟩, ⟨78, false, (539463/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨269, false, (535909/1000000)⟩, ⟨26, true, (15489/125000)⟩, ⟨579, true, (15597/125000)⟩, ⟨79, true, (104983/1000000)⟩, ⟨457, true, (129059/1000000)⟩, ⟨456, true, (25719/200000)⟩, ⟨467, true, (15443/100000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨289, false, (102326634357887/125500000000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨89, false, (205356348568403/251000000000000)⟩, ⟨59, false, (112848029697039/251000000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨29, true, (36786683899301/251000000000000)⟩, ⟨28, true, (144639501783/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 43, 48, 49, 51, 53, 56, 57, 59, 62, 64, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [9, 74, 52], ⟨269, true, (94563/250000)⟩⟩, ⟨.polynomial 45, [22, 68, 38], ⟨347, true, (182963/500000)⟩⟩, ⟨.polynomial 48, [22, 68, 59], ⟨138, true, (189253/500000)⟩⟩, ⟨.polynomial 49, [20, 67, 57], ⟨139, true, (93249/250000)⟩⟩, ⟨.polynomial 56, [7], ⟨123, true, (37253/100000)⟩⟩, ⟨.polynomial 57, [12], ⟨13, true, (365491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 24, 25, 87, 21, 42, 31], ⟨467, true, (168869/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [56, 40, 41, 88, 39, 19, 6], ⟨267, true, (6051/31250)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (6051/31250)⟩, ⟨467, true, (168869/1000000)⟩, ⟨13, true, (365491/1000000)⟩, ⟨123, true, (37253/100000)⟩, ⟨139, true, (93249/250000)⟩, ⟨138, true, (189253/500000)⟩, ⟨347, true, (182963/500000)⟩, ⟨269, true, (94563/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [36, 61, 88, 19, 90, 43, 70], ⟨456, true, (129167/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [37, 62, 89, 20, 88, 25], ⟨689, true, (144723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [58, 0, 14, 90, 95, 83], ⟨268, true, (13059/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 32, 87, 33, 21, 38, 46], ⟨567, true, (21301/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [43, 64, 86, 4, 90, 3, 73], ⟨457, true, (129569/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [44, 65, 87, 5, 86, 3], ⟨789, true, (145549/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [60, 0, 88, 14, 98, 93], ⟨79, true, (105321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [60, 40, 35, 36, 41, 76, 74], ⟨569, true, (27177/125000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (27177/125000)⟩, ⟨79, true, (105321/1000000)⟩, ⟨789, true, (145549/1000000)⟩, ⟨457, true, (129569/1000000)⟩, ⟨567, true, (21301/125000)⟩, ⟨268, true, (13059/125000)⟩, ⟨689, true, (144723/1000000)⟩, ⟨456, true, (129167/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [61, 76, 33, 14, 85, 79], ⟨157, true, (12051/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [61, 31, 82, 38, 12, 94, 92], ⟨126, true, (35667/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 1, 35, 45, 88, 80, 42], ⟨478, true, (21909/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [61, 3, 84, 87, 21, 20], ⟨236, true, (165189/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [62, 4, 85, 88, 89, 16], ⟨136, true, (48189/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [62, 74, 87, 88, 15, 40, 27], ⟨16, true, (14147/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [61, 77, 3, 82, 30, 28], ⟨17, true, (78427/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [62, 78, 4, 83, 94, 20], ⟨137, true, (187361/1000000)⟩⟩]
def state19 : List Endpoint := [⟨137, true, (187361/1000000)⟩, ⟨17, true, (78427/500000)⟩, ⟨16, true, (14147/50000)⟩, ⟨136, true, (48189/250000)⟩, ⟨236, true, (165189/1000000)⟩, ⟨478, true, (21909/100000)⟩, ⟨126, true, (35667/100000)⟩, ⟨157, true, (12051/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨137, true, (187361/1000000)⟩, ⟨17, true, (78427/500000)⟩, ⟨16, true, (14147/50000)⟩, ⟨136, true, (48189/250000)⟩, ⟨236, true, (165189/1000000)⟩, ⟨478, true, (21909/100000)⟩, ⟨126, true, (35667/100000)⟩, ⟨157, true, (12051/100000)⟩, ⟨569, true, (27177/125000)⟩, ⟨79, true, (105321/1000000)⟩, ⟨789, true, (145549/1000000)⟩, ⟨457, true, (129569/1000000)⟩, ⟨567, true, (21301/125000)⟩, ⟨268, true, (13059/125000)⟩, ⟨456, true, (129167/1000000)⟩, ⟨267, true, (6051/31250)⟩, ⟨467, true, (168869/1000000)⟩, ⟨13, true, (365491/1000000)⟩, ⟨123, true, (37253/100000)⟩, ⟨239, true, (471797/1000000)⟩, ⟨78, true, (387729/1000000)⟩, ⟨257, true, (76531/500000)⟩, ⟨256, true, (98591/500000)⟩, ⟨47, true, (95661/500000)⟩, ⟨46, true, (4827/31250)⟩, ⟨36, true, (44609/200000)⟩, ⟨78, false, (539463/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨269, false, (535909/1000000)⟩, ⟨26, true, (15489/125000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨89, false, (205356348568403/251000000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨28, true, (144639501783/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 25, 29, 34, 36, 37, 39, 47, 52, 53, 54, 55, 56, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [28, 49, 12, 7, 74, 17, 25], ⟨37, true, (357489/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [28, 44, 46, 50, 19, 5, 20], ⟨237, true, (145413/500000)⟩⟩, ⟨.polynomial 58, [1, 11, 57], ⟨39, true, (55581/100000)⟩⟩, ⟨.polynomial 59, [26, 4, 54], ⟨14, true, (55147/125000)⟩⟩, ⟨.polynomial 0, [6, 75, 52], ⟨18, true, (23447/50000)⟩⟩, ⟨.polynomial 60, [9, 27, 64], ⟨235, true, (455371/1000000)⟩⟩, ⟨.polynomial 1, [4, 71, 61], ⟨239, true, (238413/500000)⟩⟩, ⟨.polynomial 61, [13, 20, 55], ⟨128, true, (277071/500000)⟩⟩]
def state20 : List Endpoint := [⟨128, true, (277071/500000)⟩, ⟨239, true, (238413/500000)⟩, ⟨235, true, (455371/1000000)⟩, ⟨18, true, (23447/50000)⟩, ⟨14, true, (55147/125000)⟩, ⟨39, true, (55581/100000)⟩, ⟨237, true, (145413/500000)⟩, ⟨37, true, (357489/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [23, 73, 51], ⟨269, true, (23727/62500)⟩⟩, ⟨.polynomial 63, [68, 67, 21], ⟨357, true, (44551/125000)⟩⟩, ⟨.polynomial 2, [69, 66, 18], ⟨359, true, (50427/125000)⟩⟩, ⟨.polynomial 64, [14, 68, 59], ⟨138, true, (94689/250000)⟩⟩, ⟨.polynomial 65, [12, 67, 57], ⟨139, true, (373361/1000000)⟩⟩, ⟨.polynomial 66, [64, 29, 62], ⟨146, true, (354869/1000000)⟩⟩, ⟨.polynomial 3, [65, 19, 60], ⟨148, true, (40509/100000)⟩⟩, ⟨.polynomial 4, [89, 71, 12, 74, 50], ⟨36, true, (112737/500000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (112737/500000)⟩, ⟨148, true, (40509/100000)⟩, ⟨146, true, (354869/1000000)⟩, ⟨139, true, (373361/1000000)⟩, ⟨138, true, (94689/250000)⟩, ⟨359, true, (50427/125000)⟩, ⟨357, true, (44551/125000)⟩, ⟨269, true, (23727/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 5, [10, 72, 9, 75, 51], ⟨236, true, (10427/62500)⟩⟩, ⟨.polynomial 67, [80, 20, 79, 76, 53], ⟨346, true, (118991/1000000)⟩⟩, ⟨.polynomial 7, [78, 74, 77, 5, 53], ⟨136, true, (96411/500000)⟩⟩, ⟨.polynomial 8, [15, 65, 14, 70, 51], ⟨17, true, (158993/1000000)⟩⟩, ⟨.polynomial 68, [80, 71, 20, 74, 58], ⟨157, true, (12059/100000)⟩⟩, ⟨.polynomial 10, [83, 67, 9, 72, 53], ⟨137, true, (37481/200000)⟩⟩, ⟨.polynomial 69, [76, 69, 8, 72, 50], ⟨149, true, (161577/1000000)⟩⟩, ⟨.polynomial 15, [94, 33, 93, 67, 49], ⟨689, true, (36183/250000)⟩⟩]
def state22 : List Endpoint := [⟨689, true, (36183/250000)⟩, ⟨149, true, (161577/1000000)⟩, ⟨137, true, (37481/200000)⟩, ⟨157, true, (12059/100000)⟩, ⟨17, true, (158993/1000000)⟩, ⟨136, true, (96411/500000)⟩, ⟨346, true, (118991/1000000)⟩, ⟨236, true, (10427/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [89, 0, 88, 67, 53], ⟨789, true, (2911/20000)⟩⟩, ⟨.polynomial 70, [11, 14, 72, 88, 2, 84, 61], ⟨469, true, (250703/1000000)⟩⟩, ⟨.polynomial 71, [99, 4, 37, 43, 98, 88, 62], ⟨47, true, (12259/62500)⟩⟩, ⟨.polynomial 72, [96, 8, 41, 45, 94, 87, 65], ⟨256, true, (40239/200000)⟩⟩, ⟨.polynomial 27, [72, 25, 48, 84, 99, 83, 61], ⟨67, true, (104357/500000)⟩⟩, ⟨.polynomial 31, [72, 21, 94, 77, 20, 75, 60], ⟨267, true, (19819/100000)⟩⟩, ⟨.polynomial 33, [3, 10, 81], ⟨14, true, (448137/1000000)⟩⟩, ⟨.polynomial 34, [103, 11, 10], ⟨15, true, (372583/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (372583/1000000)⟩, ⟨14, true, (448137/1000000)⟩, ⟨267, true, (19819/100000)⟩, ⟨67, true, (104357/500000)⟩, ⟨256, true, (40239/200000)⟩, ⟨47, true, (12259/62500)⟩, ⟨469, true, (250703/1000000)⟩, ⟨789, true, (2911/20000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 37, [3, 103, 76], ⟨78, true, (197357/500000)⟩⟩, ⟨.polynomial 38, [4, 42, 76], ⟨69, true, (81407/200000)⟩⟩, ⟨.polynomial 39, [17, 101, 16], ⟨234, true, (378823/1000000)⟩⟩, ⟨.polynomial 40, [18, 7, 94], ⟨235, true, (461027/1000000)⟩⟩, ⟨.polynomial 44, [6, 101, 79], ⟨269, true, (38419/100000)⟩⟩, ⟨.polynomial 45, [19, 95, 53], ⟨347, true, (19043/50000)⟩⟩, ⟨.polynomial 48, [19, 95, 86], ⟨138, true, (189411/500000)⟩⟩, ⟨.polynomial 49, [17, 94, 84], ⟨139, true, (74681/200000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (74681/200000)⟩, ⟨138, true, (189411/500000)⟩, ⟨347, true, (19043/50000)⟩, ⟨269, true, (38419/100000)⟩, ⟨235, true, (461027/1000000)⟩, ⟨234, true, (378823/1000000)⟩, ⟨69, true, (81407/200000)⟩, ⟨78, true, (197357/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [5], ⟨123, true, (378823/1000000)⟩⟩, ⟨.polynomial 57, [9], ⟨13, true, (372583/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [83, 21, 22, 114, 66, 56, 28], ⟨467, true, (85807/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [69, 87, 114, 14, 116, 54, 96], ⟨456, true, (25851/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [70, 88, 115, 15, 114, 19], ⟨689, true, (144733/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [85, 0, 11, 116, 120, 109], ⟨268, true, (52237/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [85, 28, 113, 29, 67, 36, 57], ⟨567, true, (171753/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [76, 90, 112, 17, 116, 3, 99], ⟨457, true, (8099/62500)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (8099/62500)⟩, ⟨567, true, (171753/1000000)⟩, ⟨268, true, (52237/500000)⟩, ⟨689, true, (144733/1000000)⟩, ⟨456, true, (25851/200000)⟩, ⟨467, true, (85807/500000)⟩, ⟨13, true, (372583/1000000)⟩, ⟨123, true, (378823/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨457, true, (8099/62500)⟩, ⟨567, true, (171753/1000000)⟩, ⟨268, true, (52237/500000)⟩, ⟨456, true, (25851/200000)⟩, ⟨467, true, (85807/500000)⟩, ⟨13, true, (372583/1000000)⟩, ⟨123, true, (378823/1000000)⟩, ⟨139, true, (74681/200000)⟩, ⟨138, true, (189411/500000)⟩, ⟨347, true, (19043/50000)⟩, ⟨269, true, (38419/100000)⟩, ⟨235, true, (461027/1000000)⟩, ⟨78, true, (197357/500000)⟩, ⟨14, true, (448137/1000000)⟩, ⟨256, true, (40239/200000)⟩, ⟨47, true, (12259/62500)⟩, ⟨469, true, (250703/1000000)⟩, ⟨149, true, (161577/1000000)⟩, ⟨137, true, (37481/200000)⟩, ⟨17, true, (158993/1000000)⟩, ⟨136, true, (96411/500000)⟩, ⟨346, true, (118991/1000000)⟩, ⟨36, true, (112737/500000)⟩, ⟨148, true, (40509/100000)⟩, ⟨146, true, (354869/1000000)⟩, ⟨359, true, (50427/125000)⟩, ⟨357, true, (44551/125000)⟩, ⟨239, true, (238413/500000)⟩, ⟨18, true, (23447/50000)⟩, ⟨79, true, (105321/1000000)⟩, ⟨46, true, (4827/31250)⟩, ⟨78, false, (539463/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨269, false, (535909/1000000)⟩, ⟨26, true, (15489/125000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (30077797777837/125500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 34, 37, 38, 41, 43, 57, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [43, 24, 20, 21, 25, 56, 54], ⟨569, true, (7099/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [44, 56, 19, 10, 65, 59], ⟨157, true, (120599/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [44, 18, 62, 23, 8, 74, 72], ⟨126, true, (361681/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 1, 21, 29, 68, 60, 26], ⟨478, true, (22777/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [44, 3, 64, 67, 15, 31], ⟨236, true, (33569/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [45, 4, 65, 68, 69, 12], ⟨136, true, (192829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [46, 5, 66, 69, 49, 64, 23], ⟨146, false, (466211/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [46, 55, 68, 69, 12, 26, 35], ⟨16, true, (57997/200000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (57997/200000)⟩, ⟨146, false, (466211/1000000)⟩, ⟨136, true, (192829/1000000)⟩, ⟨236, true, (33569/200000)⟩, ⟨478, true, (22777/100000)⟩, ⟨126, true, (361681/1000000)⟩, ⟨157, true, (120599/1000000)⟩, ⟨569, true, (7099/31250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 61, 12, 63, 89, 87, 43], ⟨27, true, (122297/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [46, 59, 5, 64, 22, 37], ⟨17, true, (160209/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [47, 60, 6, 65, 76, 18], ⟨137, true, (187417/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [44, 64, 12, 9, 89, 16, 33], ⟨37, true, (90353/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [44, 59, 61, 65, 18, 7, 39], ⟨237, true, (294951/1000000)⟩⟩, ⟨.polynomial 58, [1, 42, 72], ⟨39, true, (559733/1000000)⟩⟩, ⟨.polynomial 59, [29, 4, 69], ⟨14, true, (449353/1000000)⟩⟩, ⟨.polynomial 0, [7, 90, 67], ⟨18, true, (95197/200000)⟩⟩]
def state27 : List Endpoint := [⟨18, true, (95197/200000)⟩, ⟨14, true, (449353/1000000)⟩, ⟨39, true, (559733/1000000)⟩, ⟨237, true, (294951/1000000)⟩, ⟨37, true, (90353/250000)⟩, ⟨137, true, (187417/1000000)⟩, ⟨17, true, (160209/1000000)⟩, ⟨27, true, (122297/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 60, [11, 30, 79], ⟨235, true, (11551/25000)⟩⟩, ⟨.polynomial 1, [4, 86, 76], ⟨239, true, (480951/1000000)⟩⟩, ⟨.polynomial 61, [15, 20, 70], ⟨128, true, (111831/200000)⟩⟩, ⟨.polynomial 63, [82, 81, 20], ⟨357, true, (357753/1000000)⟩⟩, ⟨.polynomial 2, [83, 80, 19], ⟨359, true, (25823/62500)⟩⟩, ⟨.polynomial 64, [15, 82, 73], ⟨138, true, (378829/1000000)⟩⟩, ⟨.polynomial 65, [11, 81, 71], ⟨139, true, (373417/1000000)⟩⟩, ⟨.polynomial 66, [78, 27, 76], ⟨146, true, (178807/500000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (178807/500000)⟩, ⟨139, true, (373417/1000000)⟩, ⟨138, true, (378829/1000000)⟩, ⟨359, true, (25823/62500)⟩, ⟨357, true, (357753/1000000)⟩, ⟨128, true, (111831/200000)⟩, ⟨239, true, (480951/1000000)⟩, ⟨235, true, (11551/25000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨146, true, (178807/500000)⟩, ⟨139, true, (373417/1000000)⟩, ⟨138, true, (378829/1000000)⟩, ⟨359, true, (25823/62500)⟩, ⟨357, true, (357753/1000000)⟩, ⟨128, true, (111831/200000)⟩, ⟨239, true, (480951/1000000)⟩, ⟨235, true, (11551/25000)⟩, ⟨18, true, (95197/200000)⟩, ⟨14, true, (449353/1000000)⟩, ⟨39, true, (559733/1000000)⟩, ⟨137, true, (187417/1000000)⟩, ⟨27, true, (122297/1000000)⟩, ⟨136, true, (192829/1000000)⟩, ⟨478, true, (22777/100000)⟩, ⟨457, true, (8099/62500)⟩, ⟨567, true, (171753/1000000)⟩, ⟨456, true, (25851/200000)⟩, ⟨13, true, (372583/1000000)⟩, ⟨123, true, (378823/1000000)⟩, ⟨269, true, (38419/100000)⟩, ⟨78, true, (197357/500000)⟩, ⟨79, true, (105321/1000000)⟩, ⟨46, true, (4827/31250)⟩, ⟨78, false, (539463/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨269, false, (535909/1000000)⟩, ⟨26, true, (15489/125000)⟩, ⟨189, false, (120452182123/250000000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (352027/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (87329/500000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 18, 20, 24, 25, 27, 29, 30, 34, 36, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [48, 14, 43], ⟨148, true, (41377/100000)⟩⟩, ⟨.polynomial 4, [71, 54, 11, 57, 34], ⟨36, true, (3534/15625)⟩⟩, ⟨.polynomial 5, [9, 55, 8, 58, 35], ⟨236, true, (42191/250000)⟩⟩, ⟨.polynomial 67, [63, 16, 62, 59, 37], ⟨346, true, (59503/500000)⟩⟩, ⟨.polynomial 7, [61, 57, 60, 5, 37], ⟨136, true, (3013/15625)⟩⟩, ⟨.polynomial 8, [14, 48, 13, 53, 35], ⟨17, true, (40413/250000)⟩⟩, ⟨.polynomial 68, [63, 54, 17, 57, 42], ⟨157, true, (60301/500000)⟩⟩, ⟨.polynomial 10, [66, 50, 9, 55, 37], ⟨137, true, (93709/500000)⟩⟩]
def state29 : List Endpoint := [⟨137, true, (93709/500000)⟩, ⟨157, true, (60301/500000)⟩, ⟨17, true, (40413/250000)⟩, ⟨136, true, (3013/15625)⟩, ⟨346, true, (59503/500000)⟩, ⟨236, true, (42191/250000)⟩, ⟨36, true, (3534/15625)⟩, ⟨148, true, (41377/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 69, [59, 52, 8, 55, 34], ⟨149, true, (6483/40000)⟩⟩, ⟨.polynomial 71, [78, 1, 24, 27, 77, 68, 43], ⟨47, true, (49317/250000)⟩⟩, ⟨.polynomial 72, [75, 5, 27, 29, 73, 67, 46], ⟨256, true, (50557/250000)⟩⟩, ⟨.polynomial 27, [52, 21, 32, 64, 78, 63, 42], ⟨67, true, (21091/100000)⟩⟩, ⟨.polynomial 29, [84, 60, 80, 76, 24, 63, 51], ⟨257, true, (153067/1000000)⟩⟩, ⟨.polynomial 31, [53, 18, 75, 58, 33, 56, 42], ⟨267, true, (100019/500000)⟩⟩, ⟨.polynomial 33, [4, 8, 62], ⟨14, true, (5649/12500)⟩⟩, ⟨.polynomial 34, [83, 9, 8], ⟨15, true, (187627/500000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (187627/500000)⟩, ⟨14, true, (5649/12500)⟩, ⟨267, true, (100019/500000)⟩, ⟨257, true, (153067/1000000)⟩, ⟨67, true, (21091/100000)⟩, ⟨256, true, (50557/250000)⟩, ⟨47, true, (49317/250000)⟩, ⟨149, true, (6483/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 37, [4, 83, 57], ⟨78, true, (39691/100000)⟩⟩, ⟨.polynomial 39, [14, 80, 13], ⟨234, true, (38077/100000)⟩⟩, ⟨.polynomial 40, [15, 7, 74], ⟨235, true, (57999/125000)⟩⟩, ⟨.polynomial 74, [12, 35, 65], ⟨156, true, (77071/200000)⟩⟩, ⟨.polynomial 56, [2], ⟨123, true, (38077/100000)⟩⟩, ⟨.polynomial 57, [5], ⟨13, true, (187627/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 15, 16, 90, 45, 39, 22], ⟨467, true, (4303/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [47, 64, 90, 11, 92, 38, 73], ⟨456, true, (129257/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (129257/1000000)⟩, ⟨467, true, (4303/25000)⟩, ⟨13, true, (187627/500000)⟩, ⟨123, true, (38077/100000)⟩, ⟨156, true, (77071/200000)⟩, ⟨235, true, (57999/125000)⟩, ⟨234, true, (38077/100000)⟩, ⟨78, true, (39691/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 20, 87, 21, 11, 28, 39], ⟨567, true, (10749/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [52, 65, 87, 11, 90, 1, 74], ⟨457, true, (25917/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [62, 26, 21, 22, 29, 75, 73], ⟨569, true, (116227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [61, 7, 22, 83, 87, 86], ⟨346, true, (119007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 21, 20, 32, 86, 78, 27], ⟨478, true, (232041/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [62, 2, 82, 85, 10, 35], ⟨236, true, (169113/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [63, 3, 83, 86, 66, 81, 21], ⟨146, false, (233061/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [63, 72, 85, 86, 9, 25, 39], ⟨16, true, (58749/200000)⟩⟩]
def state32 : List Endpoint := [⟨16, true, (58749/200000)⟩, ⟨146, false, (233061/500000)⟩, ⟨236, true, (169113/1000000)⟩, ⟨478, true, (232041/1000000)⟩, ⟨346, true, (119007/1000000)⟩, ⟨569, true, (116227/500000)⟩, ⟨457, true, (25917/200000)⟩, ⟨567, true, (10749/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨16, true, (58749/200000)⟩, ⟨146, false, (233061/500000)⟩, ⟨236, true, (169113/1000000)⟩, ⟨478, true, (232041/1000000)⟩, ⟨346, true, (119007/1000000)⟩, ⟨569, true, (116227/500000)⟩, ⟨457, true, (25917/200000)⟩, ⟨567, true, (10749/62500)⟩, ⟨456, true, (129257/1000000)⟩, ⟨467, true, (4303/25000)⟩, ⟨13, true, (187627/500000)⟩, ⟨123, true, (38077/100000)⟩, ⟨78, true, (39691/100000)⟩, ⟨14, true, (5649/12500)⟩, ⟨256, true, (50557/250000)⟩, ⟨47, true, (49317/250000)⟩, ⟨137, true, (93709/500000)⟩, ⟨157, true, (60301/500000)⟩, ⟨136, true, (3013/15625)⟩, ⟨36, true, (3534/15625)⟩, ⟨239, true, (480951/1000000)⟩, ⟨18, true, (95197/200000)⟩, ⟨79, true, (105321/1000000)⟩, ⟨46, true, (4827/31250)⟩, ⟨78, false, (539463/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨156, false, (1604/3125)⟩, ⟨26, true, (15489/125000)⟩, ⟨148, false, (106471/200000)⟩, ⟨389, false, (11592859907313/25100000000000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨14, false, (343111/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (178967/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (68193/100000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩, ⟨35, true, (352027/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (21216809783/100000000000)⟩, ⟨24, true, (52239688839/250000000000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 21, 22, 24, 25, 27, 30, 38, 40, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 43, 9, 45, 68, 66, 27], ⟨27, true, (122303/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [29, 42, 4, 46, 14, 22], ⟨17, true, (1621/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [28, 45, 9, 19, 67, 12, 21], ⟨37, true, (45339/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [28, 41, 43, 46, 14, 5, 23], ⟨237, true, (297083/1000000)⟩⟩, ⟨.polynomial 58, [1, 26, 53], ⟨39, true, (561033/1000000)⟩⟩, ⟨.polynomial 59, [20, 3, 50], ⟨14, true, (28273/62500)⟩⟩, ⟨.polynomial 0, [6, 68, 48], ⟨18, true, (95949/200000)⟩⟩, ⟨.polynomial 60, [9, 21, 60], ⟨235, true, (464341/1000000)⟩⟩]
def state33 : List Endpoint := [⟨235, true, (464341/1000000)⟩, ⟨18, true, (95949/200000)⟩, ⟨14, true, (28273/62500)⟩, ⟨39, true, (561033/1000000)⟩, ⟨237, true, (297083/1000000)⟩, ⟨37, true, (45339/125000)⟩, ⟨17, true, (1621/10000)⟩, ⟨27, true, (122303/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 1, [4, 65, 57], ⟨239, true, (483083/1000000)⟩⟩, ⟨.polynomial 63, [62, 61, 16], ⟨357, true, (11187/31250)⟩⟩, ⟨.polynomial 2, [63, 60, 15], ⟨359, true, (209227/500000)⟩⟩, ⟨.polynomial 66, [56, 20, 54], ⟨146, true, (8953/25000)⟩⟩, ⟨.polynomial 3, [57, 15, 53], ⟨148, true, (418041/1000000)⟩⟩, ⟨.polynomial 5, [5, 63, 4, 66, 44], ⟨236, true, (169557/1000000)⟩⟩, ⟨.polynomial 8, [8, 55, 7, 59, 42], ⟨17, true, (32567/200000)⟩⟩, ⟨.polynomial 71, [79, 31, 21, 25, 78, 70, 47], ⟨47, true, (24711/125000)⟩⟩]
def state34 : List Endpoint := [⟨47, true, (24711/125000)⟩, ⟨17, true, (32567/200000)⟩, ⟨236, true, (169557/1000000)⟩, ⟨148, true, (418041/1000000)⟩, ⟨146, true, (8953/25000)⟩, ⟨359, true, (209227/500000)⟩, ⟨357, true, (11187/31250)⟩, ⟨239, true, (483083/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 27, [55, 11, 28, 66, 78, 65, 45], ⟨67, true, (105807/500000)⟩⟩, ⟨.polynomial 75, [77, 67, 25, 8, 75, 6, 50], ⟨256, true, (20263/100000)⟩⟩, ⟨.polynomial 29, [85, 63, 81, 77, 17, 66, 55], ⟨257, true, (153069/1000000)⟩⟩, ⟨.polynomial 33, [3, 4, 64], ⟨14, true, (453523/1000000)⟩⟩, ⟨.polynomial 34, [83, 5, 37], ⟨15, true, (376437/1000000)⟩⟩, ⟨.polynomial 39, [7, 79, 25], ⟨234, true, (95391/250000)⟩⟩, ⟨.polynomial 40, [8, 4, 75], ⟨235, true, (465187/1000000)⟩⟩, ⟨.polynomial 56, [1], ⟨123, true, (95391/250000)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (95391/250000)⟩, ⟨235, true, (465187/1000000)⟩, ⟨234, true, (95391/250000)⟩, ⟨15, true, (376437/1000000)⟩, ⟨14, true, (453523/1000000)⟩, ⟨257, true, (153069/1000000)⟩, ⟨256, true, (20263/100000)⟩, ⟨67, true, (105807/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨123, true, (95391/250000)⟩, ⟨235, true, (465187/1000000)⟩, ⟨15, true, (376437/1000000)⟩, ⟨14, true, (453523/1000000)⟩, ⟨257, true, (153069/1000000)⟩, ⟨256, true, (20263/100000)⟩, ⟨67, true, (105807/500000)⟩, ⟨47, true, (24711/125000)⟩, ⟨17, true, (32567/200000)⟩, ⟨236, true, (169557/1000000)⟩, ⟨148, true, (418041/1000000)⟩, ⟨146, true, (8953/25000)⟩, ⟨359, true, (209227/500000)⟩, ⟨357, true, (11187/31250)⟩, ⟨239, true, (483083/1000000)⟩, ⟨18, true, (95949/200000)⟩, ⟨346, true, (119007/1000000)⟩, ⟨457, true, (25917/200000)⟩, ⟨456, true, (129257/1000000)⟩, ⟨137, true, (93709/500000)⟩, ⟨157, true, (60301/500000)⟩, ⟨136, true, (3013/15625)⟩, ⟨46, true, (4827/31250)⟩, ⟨78, false, (539463/1000000)⟩, ⟨169, false, (380439/1000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨349, false, (156376191638979/251000000000000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (133781853487/500000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩]
theorem retainChecked36 : references state35 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 28, 30, 32, 40, 41, 42, 47, 48, 49, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 57, [2], ⟨13, true, (376437/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [33, 21, 9, 57, 23, 19, 12], ⟨467, true, (43051/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [25, 36, 57, 8, 59, 19, 44], ⟨456, true, (64629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [34, 19, 55, 12, 7, 16, 20], ⟨567, true, (172023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [34, 15, 25, 20, 16, 45, 43], ⟨569, true, (234957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 25, 24, 18, 53, 47, 15], ⟨478, true, (233983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [33, 1, 50, 53, 7, 20], ⟨236, true, (169709/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [33, 41, 52, 53, 6, 15, 22], ⟨16, true, (73893/250000)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (73893/250000)⟩, ⟨236, true, (169709/1000000)⟩, ⟨478, true, (233983/1000000)⟩, ⟨569, true, (234957/1000000)⟩, ⟨567, true, (172023/1000000)⟩, ⟨456, true, (64629/500000)⟩, ⟨467, true, (43051/250000)⟩, ⟨13, true, (376437/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [33, 44, 2, 48, 11, 23], ⟨17, true, (163037/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [33, 42, 44, 47, 9, 2, 23], ⟨237, true, (298103/1000000)⟩⟩, ⟨.polynomial 59, [17, 1, 50], ⟨14, true, (18149/40000)⟩⟩, ⟨.polynomial 0, [3, 66, 48], ⟨18, true, (120393/250000)⟩⟩, ⟨.polynomial 60, [5, 17, 59], ⟨235, true, (465339/1000000)⟩⟩, ⟨.polynomial 1, [3, 64, 56], ⟨239, true, (484103/1000000)⟩⟩, ⟨.polynomial 63, [61, 60, 10], ⟨357, true, (358023/1000000)⟩⟩, ⟨.polynomial 2, [62, 59, 10], ⟨359, true, (420957/1000000)⟩⟩]
def state37 : List Endpoint := [⟨359, true, (420957/1000000)⟩, ⟨357, true, (358023/1000000)⟩, ⟨239, true, (484103/1000000)⟩, ⟨235, true, (465339/1000000)⟩, ⟨18, true, (120393/250000)⟩, ⟨14, true, (18149/40000)⟩, ⟨237, true, (298103/1000000)⟩, ⟨17, true, (163037/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 66, [56, 14, 54], ⟨146, true, (89551/250000)⟩⟩, ⟨.polynomial 3, [57, 11, 53], ⟨148, true, (419983/1000000)⟩⟩, ⟨.polynomial 5, [5, 62, 4, 65, 45], ⟨236, true, (169919/1000000)⟩⟩, ⟨.polynomial 8, [8, 55, 7, 59, 44], ⟨17, true, (2553/15625)⟩⟩, ⟨.polynomial 71, [77, 39, 37, 19, 76, 69, 48], ⟨47, true, (98937/500000)⟩⟩, ⟨.polynomial 75, [74, 65, 18, 7, 73, 5, 50], ⟨256, true, (12701/62500)⟩⟩, ⟨.polynomial 33, [1, 2, 62], ⟨14, true, (227133/500000)⟩⟩, ⟨.polynomial 34, [79, 3, 43], ⟨15, true, (188497/500000)⟩⟩]
def state38 : List Endpoint := [⟨15, true, (188497/500000)⟩, ⟨14, true, (227133/500000)⟩, ⟨256, true, (12701/62500)⟩, ⟨47, true, (98937/500000)⟩, ⟨17, true, (2553/15625)⟩, ⟨236, true, (169919/1000000)⟩, ⟨148, true, (419983/1000000)⟩, ⟨146, true, (89551/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 39, [5, 76, 40], ⟨234, true, (190963/500000)⟩⟩, ⟨.polynomial 40, [6, 3, 72], ⟨235, true, (93227/200000)⟩⟩, ⟨.polynomial 56, [1], ⟨123, true, (190963/500000)⟩⟩, ⟨.polynomial 57, [3], ⟨13, true, (188497/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 48, 8, 84, 50, 25, 11], ⟨467, true, (172219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 45, 81, 10, 33, 14, 46], ⟨567, true, (17203/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [60, 13, 51, 46, 14, 71, 69], ⟨569, true, (118041/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 51, 50, 16, 79, 73, 13], ⟨478, true, (234841/1000000)⟩⟩]
def state39 : List Endpoint := [⟨478, true, (234841/1000000)⟩, ⟨569, true, (118041/500000)⟩, ⟨567, true, (17203/100000)⟩, ⟨467, true, (172219/1000000)⟩, ⟨13, true, (188497/500000)⟩, ⟨123, true, (190963/500000)⟩, ⟨235, true, (93227/200000)⟩, ⟨234, true, (190963/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨478, true, (234841/1000000)⟩, ⟨569, true, (118041/500000)⟩, ⟨567, true, (17203/100000)⟩, ⟨467, true, (172219/1000000)⟩, ⟨13, true, (188497/500000)⟩, ⟨123, true, (190963/500000)⟩, ⟨235, true, (93227/200000)⟩, ⟨14, true, (227133/500000)⟩, ⟨256, true, (12701/62500)⟩, ⟨47, true, (98937/500000)⟩, ⟨17, true, (2553/15625)⟩, ⟨239, true, (484103/1000000)⟩, ⟨18, true, (120393/250000)⟩, ⟨456, true, (64629/500000)⟩, ⟨257, true, (153069/1000000)⟩, ⟨346, true, (119007/1000000)⟩, ⟨457, true, (25917/200000)⟩, ⟨137, true, (93709/500000)⟩, ⟨157, true, (60301/500000)⟩, ⟨136, true, (3013/15625)⟩, ⟨46, true, (4827/31250)⟩, ⟨169, false, (380439/1000000)⟩, ⟨148, false, (106471/200000)⟩, ⟨378, false, (92923047193/250000000000)⟩, ⟨359, false, (130431651/251000000)⟩, ⟨135, false, (412671/500000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨234, false, (283181670997/500000000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (133368331067/500000000000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 18, 20, 29, 36, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [24, 1, 40, 43, 6, 11], ⟨236, true, (170061/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [24, 31, 42, 43, 5, 11, 13], ⟨16, true, (296447/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [24, 34, 2, 38, 9, 14], ⟨17, true, (81743/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [24, 32, 34, 37, 8, 2, 14], ⟨237, true, (298621/1000000)⟩⟩, ⟨.polynomial 59, [13, 1, 40], ⟨14, true, (11359/25000)⟩⟩, ⟨.polynomial 0, [3, 55, 38], ⟨18, true, (482447/1000000)⟩⟩, ⟨.polynomial 60, [5, 14, 49], ⟨235, true, (466277/1000000)⟩⟩, ⟨.polynomial 1, [3, 54, 46], ⟨239, true, (484621/1000000)⟩⟩]
def state40 : List Endpoint := [⟨239, true, (484621/1000000)⟩, ⟨235, true, (466277/1000000)⟩, ⟨18, true, (482447/1000000)⟩, ⟨14, true, (11359/25000)⟩, ⟨237, true, (298621/1000000)⟩, ⟨17, true, (81743/500000)⟩, ⟨16, true, (296447/1000000)⟩, ⟨236, true, (170061/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 63, [51, 50, 10], ⟨357, true, (35803/100000)⟩⟩, ⟨.polynomial 2, [52, 49, 10], ⟨359, true, (211041/500000)⟩⟩, ⟨.polynomial 66, [46, 13, 44], ⟨146, true, (358219/1000000)⟩⟩, ⟨.polynomial 3, [47, 11, 43], ⟨148, true, (420841/1000000)⟩⟩, ⟨.polynomial 5, [5, 52, 4, 55, 36], ⟨236, true, (170179/1000000)⟩⟩, ⟨.polynomial 8, [8, 45, 7, 49, 35], ⟨17, true, (32731/200000)⟩⟩, ⟨.polynomial 71, [66, 31, 30, 18, 65, 59, 39], ⟨47, true, (197961/1000000)⟩⟩, ⟨.polynomial 33, [0, 1, 51], ⟨14, true, (56827/125000)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (56827/125000)⟩, ⟨47, true, (197961/1000000)⟩, ⟨17, true, (32731/200000)⟩, ⟨236, true, (170179/1000000)⟩, ⟨148, true, (420841/1000000)⟩, ⟨146, true, (358219/1000000)⟩, ⟨359, true, (211041/500000)⟩, ⟨357, true, (35803/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 34, [67, 2, 34], ⟨15, true, (377257/1000000)⟩⟩, ⟨.polynomial 57, [0], ⟨13, true, (377257/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 36, 4, 69, 38, 31, 7], ⟨467, true, (172221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 34, 67, 6, 33, 10, 35], ⟨567, true, (172031/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [46, 9, 39, 35, 10, 57, 55], ⟨569, true, (236579/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 39, 38, 12, 65, 59, 9], ⟨478, true, (14701/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [45, 52, 63, 64, 4, 8, 16], ⟨16, true, (296863/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [45, 55, 1, 59, 7, 17], ⟨17, true, (1637/10000)⟩⟩]
def state42 : List Endpoint := [⟨17, true, (1637/10000)⟩, ⟨16, true, (296863/1000000)⟩, ⟨478, true, (14701/62500)⟩, ⟨569, true, (236579/1000000)⟩, ⟨567, true, (172031/1000000)⟩, ⟨467, true, (172221/1000000)⟩, ⟨13, true, (377257/1000000)⟩, ⟨15, true, (377257/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨17, true, (1637/10000)⟩, ⟨16, true, (296863/1000000)⟩, ⟨478, true, (14701/62500)⟩, ⟨569, true, (236579/1000000)⟩, ⟨567, true, (172031/1000000)⟩, ⟨467, true, (172221/1000000)⟩, ⟨47, true, (197961/1000000)⟩, ⟨456, true, (64629/500000)⟩, ⟨346, true, (119007/1000000)⟩, ⟨137, true, (93709/500000)⟩, ⟨157, true, (60301/500000)⟩, ⟨136, true, (3013/15625)⟩, ⟨46, true, (4827/31250)⟩, ⟨148, false, (106471/200000)⟩, ⟨135, false, (412671/500000)⟩, ⟨134, false, (821033/1000000)⟩, ⟨15, false, (141591959481/250000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 9, 37, 39, 41, 42, 43, 44, 46, 49, 50, 52, 56, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 59, [6, 0, 21], ⟨14, true, (454661/1000000)⟩⟩, ⟨.polynomial 0, [2, 33, 19], ⟨18, true, (482863/1000000)⟩⟩, ⟨.polynomial 63, [28, 27, 6], ⟨357, true, (358031/1000000)⟩⟩, ⟨.polynomial 2, [29, 27, 6], ⟨359, true, (422579/1000000)⟩⟩, ⟨.polynomial 66, [25, 9, 23], ⟨146, true, (358221/1000000)⟩⟩, ⟨.polynomial 3, [26, 7, 22], ⟨148, true, (13163/31250)⟩⟩, ⟨.polynomial 8, [5, 23, 4, 27, 19], ⟨17, true, (163781/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [23, 17, 0, 40, 19, 14, 2], ⟨467, true, (86111/500000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (86111/500000)⟩, ⟨17, true, (163781/1000000)⟩, ⟨148, true, (13163/31250)⟩, ⟨146, true, (358221/1000000)⟩, ⟨359, true, (422579/1000000)⟩, ⟨357, true, (358031/1000000)⟩, ⟨18, true, (482863/1000000)⟩, ⟨14, true, (454661/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [23, 3, 19, 16, 4, 30, 28], ⟨569, true, (236797/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 19, 18, 6, 36, 32, 3], ⟨478, true, (235379/1000000)⟩⟩, ⟨.polynomial 2, [36, 34, 1], ⟨359, true, (422797/1000000)⟩⟩, ⟨.polynomial 66, [32, 3, 30], ⟨146, true, (179111/500000)⟩⟩, ⟨.polynomial 3, [33, 2, 29], ⟨148, true, (421379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [28, 1, 24, 21, 2, 35, 33], ⟨569, true, (59223/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [28, 24, 23, 11, 41, 37, 1], ⟨478, true, (235449/1000000)⟩⟩, ⟨.polynomial 2, [41, 39, 1], ⟨359, true, (105723/250000)⟩⟩]
def state44 : List Endpoint := [⟨359, true, (105723/250000)⟩, ⟨478, true, (235449/1000000)⟩, ⟨569, true, (59223/250000)⟩, ⟨148, true, (421379/1000000)⟩, ⟨146, true, (179111/500000)⟩, ⟨359, true, (422797/1000000)⟩, ⟨478, true, (235379/1000000)⟩, ⟨569, true, (236797/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨359, true, (105723/250000)⟩, ⟨478, true, (235449/1000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 33, 36, 37, 40, 42, 43, 44, 45, 46, 47, 48, 49] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [4, 1, 2], ⟨148, true, (421449/1000000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (421449/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-105723/250000),[])]
def factor3 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-421449/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5]),(-1,[3])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (105723/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((105723/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (421449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((421449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((5393/40000),(317667/1000000)), ((33881/250000),(76551/250000)), ((45041/62500),(165061/200000)), ((35097/50000),(41051/50000)), ((45041/62500),(165061/200000)), ((35097/50000),(41051/50000)), ((122903/200000),(146461/200000)), ((20147/62500),(459203/1000000)), ((165121/500000),(229183/500000)), ((299199/500000),(36401/50000)), ((931271/1000000),1), ((144339/500000),(399571/1000000)), ((76729191/251000000),(402413/1000000)), ((925027/1000000),1)]

def box0 : Box := [((134811/1000000),(159179/500000)), ((33881/250000),(15311/50000)), ((352027/500000),(165061/200000)), ((700663/1000000),(821033/1000000)), ((89909/125000),(412671/500000)), ((68193/100000),(821033/1000000)), ((301149/500000),(45781/62500)), ((319257/1000000),(460997/1000000)), ((329033/1000000),(18351/40000)), ((59073/100000),(728147/1000000)), ((921381/1000000),1), ((144339/500000),(12487/31250)), ((76729191/251000000),(8049/20000)), ((456209/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(159179/500000)⟩, ⟨1,2,false,(165061/200000)⟩, ⟨1,10,true,(921381/1000000)⟩, ⟨2,4,true,(89909/125000)⟩, ⟨2,12,false,(8049/20000)⟩, ⟨3,3,true,(700663/1000000)⟩, ⟨3,11,false,(12487/31250)⟩, ⟨4,13,true,(456209/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((134811/1000000),(159179/500000)), ((33881/250000),(15311/50000)), ((352027/500000),(165061/200000)), ((700663/1000000),(821033/1000000)), ((89909/125000),(412671/500000)), ((68193/100000),(821033/1000000)), ((60541/100000),(366161/500000)), ((80121/250000),(459393/1000000)), ((164667/500000),(45841/100000)), ((59241/100000),(728033/1000000)), ((921381/1000000),1), ((144339/500000),(12487/31250)), ((76729191/251000000),(8049/20000)), ((456209/500000),1)]
def cutGroup1 : List Cut := [⟨5,9,false,(728033/1000000)⟩, ⟨6,8,false,(45841/100000)⟩, ⟨6,9,true,(59241/100000)⟩, ⟨7,7,true,(80121/250000)⟩, ⟨8,7,false,(459393/1000000)⟩, ⟨9,8,true,(164667/500000)⟩, ⟨10,6,false,(366161/500000)⟩, ⟨11,6,true,(60541/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((5393/40000),(317667/1000000)), ((33881/250000),(76551/250000)), ((89909/125000),(165061/200000)), ((700663/1000000),(41051/50000)), ((89909/125000),(165061/200000)), ((700663/1000000),(41051/50000)), ((60541/100000),(366161/500000)), ((80121/250000),(459393/1000000)), ((164667/500000),(45841/100000)), ((59241/100000),(728033/1000000)), ((921381/1000000),1), ((144339/500000),(12487/31250)), ((76729191/251000000),(8049/20000)), ((456209/500000),1)]
def cutGroup2 : List Cut := [⟨12,5,true,(700663/1000000)⟩, ⟨13,2,true,(89909/125000)⟩, ⟨13,4,false,(165061/200000)⟩, ⟨14,0,true,(5393/40000)⟩, ⟨15,3,false,(41051/50000)⟩, ⟨16,5,false,(41051/50000)⟩, ⟨0,0,false,(317667/1000000)⟩, ⟨17,1,false,(76551/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((5393/40000),(317667/1000000)), ((33881/250000),(76551/250000)), ((89909/125000),(165061/200000)), ((35097/50000),(41051/50000)), ((359651/500000),(165061/200000)), ((700663/1000000),(41051/50000)), ((60541/100000),(366161/500000)), ((80121/250000),(459393/1000000)), ((164667/500000),(229183/500000)), ((59241/100000),(36401/50000)), ((232813/250000),1), ((144339/500000),(399571/1000000)), ((76729191/251000000),(402413/1000000)), ((924223/1000000),1)]
def cutGroup3 : List Cut := [⟨1,10,true,(232813/250000)⟩, ⟨2,4,true,(359651/500000)⟩, ⟨2,12,false,(402413/1000000)⟩, ⟨3,3,true,(35097/50000)⟩, ⟨3,11,false,(399571/1000000)⟩, ⟨4,13,true,(924223/1000000)⟩, ⟨5,9,false,(36401/50000)⟩, ⟨6,8,false,(229183/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((5393/40000),(317667/1000000)), ((33881/250000),(76551/250000)), ((89909/125000),(165061/200000)), ((35097/50000),(41051/50000)), ((359651/500000),(165061/200000)), ((35097/50000),(41051/50000)), ((307201/500000),(146461/200000)), ((320969/1000000),(459219/1000000)), ((20587/62500),(229183/500000)), ((597747/1000000),(36401/50000)), ((232813/250000),1), ((144339/500000),(399571/1000000)), ((76729191/251000000),(402413/1000000)), ((924223/1000000),1)]
def cutGroup4 : List Cut := [⟨6,9,true,(296377/500000)⟩, ⟨7,7,true,(320969/1000000)⟩, ⟨8,7,false,(459219/1000000)⟩, ⟨9,8,true,(20587/62500)⟩, ⟨10,6,false,(146461/200000)⟩, ⟨11,6,true,(307201/500000)⟩, ⟨18,9,true,(597747/1000000)⟩, ⟨12,5,true,(35097/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((5393/40000),(317667/1000000)), ((33881/250000),(76551/250000)), ((359651/500000),(165061/200000)), ((35097/50000),(41051/50000)), ((45041/62500),(165061/200000)), ((35097/50000),(41051/50000)), ((122903/200000),(146461/200000)), ((20147/62500),(459203/1000000)), ((165121/500000),(229183/500000)), ((597747/1000000),(36401/50000)), ((931271/1000000),1), ((144339/500000),(399571/1000000)), ((76729191/251000000),(402413/1000000)), ((925027/1000000),1)]
def cutGroup5 : List Cut := [⟨13,2,true,(359651/500000)⟩, ⟨1,10,true,(931271/1000000)⟩, ⟨2,4,true,(45041/62500)⟩, ⟨4,13,true,(925027/1000000)⟩, ⟨7,7,true,(20147/62500)⟩, ⟨8,7,false,(459203/1000000)⟩, ⟨9,8,true,(165121/500000)⟩, ⟨11,6,true,(122903/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨18,9,true,(299199/500000)⟩, ⟨13,2,true,(45041/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  exact coordinate_bounds p hbox hs hstate45


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-39717481973/200000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6144349299/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-25005549401/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9883622001/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-223894630237/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-15765060663/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-69938263497/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-3412477317/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-78780323787/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-781660527/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-18054255993/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-24101653797/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,6,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-78309830041/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-26229/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((1163592469/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,7,9) false) := by
    apply Bracket.fact_intro (3,7,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((1492830333997/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-51193937521/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-12891862422469/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-105613770177/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-21476959011/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((76579900183/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((41720919671/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]),(-1,[3])]
def factor3 : Polynomial := [(1,[2]),(-1,[4])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2]), ((165061/200000),[])]
def factor14 : Polynomial := [(-1,[3]), ((41051/50000),[])]
def factor15 : Polynomial := [(1,[7]), ((-20147/62500),[])]
def factor16 : Polynomial := [(1,[11]), ((-144339/500000),[])]
def factor17 : Polynomial := [(-1,[13]), (1,[])]
def factor18 : Polynomial := [(-1,[4]), ((165061/200000),[])]
def factor19 : Polynomial := [(1,[8]), ((-165121/500000),[])]
def factor20 : Polynomial := [(1,[3]), ((-35097/50000),[])]
def factor21 : Polynomial := [(-1,[10]), (1,[])]
def factor22 : Polynomial := [(1,[12]), ((-76729191/251000000),[])]
def factor23 : Polynomial := [(-1,[5]), ((41051/50000),[])]
def factor24 : Polynomial := [(1,[4]), ((-45041/62500),[])]
def factor25 : Polynomial := [(-1,[6]), ((146461/200000),[])]
def factor26 : Polynomial := [(-1,[9]), ((36401/50000),[])]
def factor27 : Polynomial := [(-1,[7]), ((459203/1000000),[])]
def factor28 : Polynomial := [(1,[6]), ((-122903/200000),[])]
def factor29 : Polynomial := [(1,[9]), ((-299199/500000),[])]
def factor30 : Polynomial := [(-1,[8]), ((229183/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30], [(2,[13, 14]), (4,[13, 15]), (2,[13, 16]), (52,[13, 17]), (37,[14, 18]), (27,[14, 19]), (2,[20, 21]), (10,[14, 22]), (5,[18, 23]), (48,[18, 15]), (27,[18, 16]), (5,[24, 17]), (11,[23, 25]), (14,[23, 19]), (30,[23, 21]), (5,[23, 22]), (74,[25, 26]), (74,[27, 19]), (37,[25, 16]), (37,[27, 21]), (100,[28, 17]), (100,[15, 22]), (66,[19, 16]), (66,[29, 21]), (48,[30, 17]), (48,[26, 22]), (27,[0]), (10,[1]), (9,[2]), (4,[3]), (2,[4]), (48,[5]), (52,[6]), (27,[7]), (5,[8]), (11,[9]), (30,[10]), (37,[11]), (48,[12])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t5
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (165061/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (41051/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (20147/62500) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (144339/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (165061/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (165121/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (35097/50000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (76729191/251000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (41051/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (45041/62500) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (146461/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (36401/50000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (459203/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (122903/200000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (299199/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (229183/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(76729191/251000000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(144339/500000),false⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmpmmpmpph.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpphh
