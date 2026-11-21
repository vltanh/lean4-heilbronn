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

/-! The scalar contradiction of the CR/SH route Rppmpmmpmpphl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpphl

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

def splitBox : Box := [((12667/100000),(79621/200000)), ((131501/1000000),(306237/1000000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((106619/125000),1), ((35567/250000),(144339/500000)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-21457295571/125000000000))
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
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1844544567/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-20168598631/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-49688035163/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-187347/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-128839585933/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-41838192113/1004000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2913270531/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-87749183087/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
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

def seeds : List Endpoint := [⟨389, false, (52836626717707/125500000000000)⟩, ⟨378, false, (4200788409/12500000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨269, false, (1885650941951/3137500000000)⟩, ⟨128, false, (95273825349/125000000000)⟩, ⟨259, false, (140523859/251000000)⟩, ⟨237, false, (54390828753/100000000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨478, true, (9974613231/62500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (145645997501/500000000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨127, true, (180667283307/1000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (42823759539/200000000000)⟩, ⟨123, true, (121063436181/500000000000)⟩, ⟨235, true, (383667/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (4494095109/20000000000)⟩, ⟨39, true, (111955548869247/251000000000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (52836626717707/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((52836626717707/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (4200788409/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((4200788409/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (1788065703/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1788065703/3906250000))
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
    cap_seed hs (3,5,1) true (17311/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((17311/20000))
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
    cap_seed hs (3,4,1) true (416943/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((416943/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (1323580905663/1568750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((1323580905663/1568750000000))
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
    cap_seed hs (2,1,8) false (95273825349/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((95273825349/125000000000))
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
    cap_seed hs (2,3,7) true (54390828753/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((54390828753/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109004504039391/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109004504039391/125500000000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (6472855607/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-6472855607/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (9974613231/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-9974613231/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (145645997501/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-145645997501/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (2689/20000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-2689/20000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (14062501294267/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-14062501294267/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (180667283307/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-180667283307/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (113679859841/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-113679859841/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (42823759539/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-42823759539/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,1) true (121063436181/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-121063436181/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (383667/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-383667/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (20223390801/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-20223390801/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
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
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,7,8⟩
def clause : Clause := [[(-1,[123, 178]), (-1,[127, 138]), (1,[128, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(1,[237, 789]), (-1,[278, 379]), (-1,[279, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,2,6,7,9⟩
def clause : Clause := [[(-1,[268, 789]), (1,[278, 689]), (-1,[289, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 9 3 1 7 8
def clause : Clause := [[(1,[137, 289]), (-1,[178, 239]), (-1,[378, 129]), (-1,[138, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 2 6 7 8
def clause : Clause := [[(1,[267, 389]), (-1,[678, 239]), (-1,[278, 369]), (-1,[268, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 1 7 9
def clause : Clause := [[(1,[17, 689]), (-1,[179, 68]), (-1,[79, 168]), (-1,[19, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (2,6,4,5,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,2,5,6,9⟩
def clause : Clause := [[(-1,[235, 369]), (1,[236, 359]), (-1,[239, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (-1,[456, 239]), (1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,6,4,5,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [53, 45, 29], ⟨239, true, (200059/500000)⟩⟩, ⟨.polynomial 1, [3, 33, 21], ⟨136, false, (54349/200000)⟩⟩, ⟨.polynomial 2, [2, 34, 33], ⟨689, false, (235009/1000000)⟩⟩, ⟨.polynomial 3, [28, 27, 22], ⟨148, true, (345593/1000000)⟩⟩, ⟨.polynomial 4, [67, 35, 66, 41, 7], ⟨36, true, (23587/125000)⟩⟩, ⟨.polynomial 5, [43, 36, 42, 39, 3], ⟨359, true, (5203/15625)⟩⟩, ⟨.polynomial 5, [44, 37, 43, 40, 9], ⟨136, true, (161629/1000000)⟩⟩, ⟨.polynomial 6, [61, 26, 56, 42, 16], ⟨137, true, (23919/250000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (23919/250000)⟩, ⟨136, true, (161629/1000000)⟩, ⟨359, true, (5203/15625)⟩, ⟨36, true, (23587/125000)⟩, ⟨148, true, (345593/1000000)⟩, ⟨689, false, (235009/1000000)⟩, ⟨136, false, (54349/200000)⟩, ⟨239, true, (200059/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [46, 33, 0, 36, 14], ⟨157, true, (48229/500000)⟩⟩, ⟨.polynomial 8, [51, 31, 43, 37, 13], ⟨149, true, (8007/62500)⟩⟩, ⟨.polynomial 9, [56, 39, 55, 40, 21], ⟨789, true, (95409/1000000)⟩⟩, ⟨.polynomial 10, [69, 28, 67, 31, 8], ⟨18, true, (96261/250000)⟩⟩, ⟨.polynomial 10, [70, 29, 68, 32, 25], ⟨689, true, (127951/1000000)⟩⟩, ⟨.polynomial 11, [71, 2, 69, 29, 10], ⟨78, true, (39049/125000)⟩⟩, ⟨.polynomial 12, [61, 3, 58, 30, 11], ⟨278, true, (39049/125000)⟩⟩, ⟨.polynomial 13, [60, 2, 59, 30, 23], ⟨789, true, (127189/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (127189/1000000)⟩, ⟨278, true, (39049/125000)⟩, ⟨78, true, (39049/125000)⟩, ⟨689, true, (127951/1000000)⟩, ⟨18, true, (96261/250000)⟩, ⟨789, true, (95409/1000000)⟩, ⟨149, true, (8007/62500)⟩, ⟨157, true, (48229/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [45, 82, 61, 79, 15, 76, 30], ⟨237, true, (245797/1000000)⟩⟩, ⟨.polynomial 15, [36, 16, 47, 65, 52, 62, 24], ⟨137, true, (148963/1000000)⟩⟩, ⟨.polynomial 16, [43, 50, 37, 59, 14, 51, 16], ⟨478, true, (22741/125000)⟩⟩, ⟨.polynomial 17, [39, 81, 77, 53, 7, 50, 19], ⟨16, true, (122607/500000)⟩⟩, ⟨.polynomial 18, [36, 82, 6, 51, 78, 49, 20], ⟨67, true, (188079/1000000)⟩⟩, ⟨.polynomial 19, [37, 20, 6, 52, 68, 50, 21], ⟨267, true, (35587/200000)⟩⟩, ⟨.polynomial 20, [63, 41, 55, 18, 62, 42, 24], ⟨467, true, (14829/100000)⟩⟩, ⟨.polynomial 21, [60, 42, 56, 46, 59, 43, 25], ⟨567, true, (90393/500000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (90393/500000)⟩, ⟨467, true, (14829/100000)⟩, ⟨267, true, (35587/200000)⟩, ⟨67, true, (188079/1000000)⟩, ⟨16, true, (122607/500000)⟩, ⟨478, true, (22741/125000)⟩, ⟨137, true, (148963/1000000)⟩, ⟨237, true, (245797/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [61, 41, 55, 47, 18, 44, 26], ⟨569, true, (45909/200000)⟩⟩, ⟨.polynomial 23, [43, 83, 82, 45, 84, 41, 22], ⟨17, true, (13801/125000)⟩⟩, ⟨.polynomial 24, [86, 0, 17], ⟨15, true, (149933/500000)⟩⟩, ⟨.polynomial 25, [7, 85, 47], ⟨18, true, (215607/500000)⟩⟩, ⟨.polynomial 26, [7, 86, 44], ⟨78, true, (374079/1000000)⟩⟩, ⟨.polynomial 27, [12, 74, 58], ⟨239, true, (431797/1000000)⟩⟩, ⟨.polynomial 28, [8, 77, 46], ⟨278, true, (72787/200000)⟩⟩, ⟨.polynomial 29, [9, 76, 46], ⟨269, true, (72787/200000)⟩⟩]
def state3 : List Endpoint := [⟨269, true, (72787/200000)⟩, ⟨278, true, (72787/200000)⟩, ⟨239, true, (431797/1000000)⟩, ⟨78, true, (374079/1000000)⟩, ⟨18, true, (215607/500000)⟩, ⟨15, true, (149933/500000)⟩, ⟨17, true, (13801/125000)⟩, ⟨569, true, (45909/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [73, 65, 9], ⟨347, true, (33429/100000)⟩⟩, ⟨.polynomial 31, [70, 66, 9], ⟨357, true, (183393/500000)⟩⟩, ⟨.polynomial 32, [71, 65, 9], ⟨359, true, (83109/200000)⟩⟩, ⟨.polynomial 33, [17, 64, 53], ⟨139, true, (334963/1000000)⟩⟩, ⟨.polynomial 34, [61, 17, 55], ⟨148, true, (45991/125000)⟩⟩, ⟨.polynomial 35, [28, 13, 58], ⟨156, true, (92561/250000)⟩⟩, ⟨.polynomial 36, [57, 56, 22], ⟨189, true, (313189/1000000)⟩⟩, ⟨.polynomial 37, [7, 49], ⟨256, true, (41191/250000)⟩⟩]
def state4 : List Endpoint := [⟨256, true, (41191/250000)⟩, ⟨189, true, (313189/1000000)⟩, ⟨156, true, (92561/250000)⟩, ⟨148, true, (45991/125000)⟩, ⟨139, true, (334963/1000000)⟩, ⟨359, true, (83109/200000)⟩, ⟨357, true, (183393/500000)⟩, ⟨347, true, (33429/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨256, true, (41191/250000)⟩, ⟨189, true, (313189/1000000)⟩, ⟨156, true, (92561/250000)⟩, ⟨148, true, (45991/125000)⟩, ⟨139, true, (334963/1000000)⟩, ⟨359, true, (83109/200000)⟩, ⟨357, true, (183393/500000)⟩, ⟨347, true, (33429/100000)⟩, ⟨278, true, (72787/200000)⟩, ⟨239, true, (431797/1000000)⟩, ⟨78, true, (374079/1000000)⟩, ⟨18, true, (215607/500000)⟩, ⟨15, true, (149933/500000)⟩, ⟨569, true, (45909/200000)⟩, ⟨567, true, (90393/500000)⟩, ⟨267, true, (35587/200000)⟩, ⟨16, true, (122607/500000)⟩, ⟨137, true, (148963/1000000)⟩, ⟨149, true, (8007/62500)⟩, ⟨136, true, (161629/1000000)⟩, ⟨36, true, (23587/125000)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨378, false, (4200788409/12500000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (383667/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (4494095109/20000000000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 30, 33, 35, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 82, 83, 84, 85, 87, 88, 90, 91, 92, 95, 96, 98, 99, 100, 101, 103, 104, 105, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [5, 21], ⟨589, true, (24453/100000)⟩⟩, ⟨.polynomial 39, [13], ⟨13, true, (149933/500000)⟩⟩, ⟨.polynomial 40, [54], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [33, 39, 66, 19, 71, 60, 31], ⟨269, false, (17951/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [34, 40, 67, 20, 70, 47, 46], ⟨456, true, (119933/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [35, 41, 68, 21, 67, 6], ⟨689, true, (66223/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [2, 38, 61, 21, 60, 0], ⟨789, true, (669/5000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [35, 0, 62, 15, 76, 18, 71], ⟨17, true, (3257/25000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (3257/25000)⟩, ⟨789, true, (669/5000)⟩, ⟨689, true, (66223/500000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨269, false, (17951/31250)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (149933/500000)⟩, ⟨589, true, (24453/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [36, 1, 63, 16, 76, 70], ⟨79, true, (49051/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [36, 49, 26, 16, 59, 52], ⟨157, true, (107073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 50, 27, 17, 15, 51, 48], ⟨579, true, (32243/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [36, 13, 30, 60, 64, 63], ⟨346, true, (49837/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 2, 29, 18, 63, 54, 15], ⟨478, true, (209503/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [37, 26, 59, 62, 74, 22], ⟨236, true, (6773/50000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [38, 27, 60, 63, 64, 18], ⟨136, true, (6837/40000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [39, 28, 61, 64, 42, 58, 33], ⟨146, false, (507971/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, false, (507971/1000000)⟩, ⟨136, true, (6837/40000)⟩, ⟨236, true, (6773/50000)⟩, ⟨478, true, (209503/1000000)⟩, ⟨346, true, (49837/500000)⟩, ⟨579, true, (32243/250000)⟩, ⟨157, true, (107073/1000000)⟩, ⟨79, true, (49051/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [40, 29, 62, 65, 41, 54], ⟨156, false, (281271/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [39, 50, 64, 65, 15, 9, 28], ⟨16, true, (32561/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [40, 51, 65, 66, 25, 5], ⟨467, true, (30097/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,9, false⟩, [41, 52, 66, 67, 24, 8, 18], ⟨569, true, (48051/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 57, 1, 60, 72, 5], ⟨137, true, (158351/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [4, 58, 35, 11, 88, 19, 41], ⟨37, true, (307283/1000000)⟩⟩, ⟨.polynomial 41, [0, 13, 66], ⟨39, true, (99677/200000)⟩⟩, ⟨.polynomial 42, [5, 86, 59], ⟨18, true, (55811/125000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (55811/125000)⟩, ⟨39, true, (99677/200000)⟩, ⟨37, true, (307283/1000000)⟩, ⟨137, true, (158351/1000000)⟩, ⟨569, true, (48051/200000)⟩, ⟨467, true, (30097/200000)⟩, ⟨16, true, (32561/125000)⟩, ⟨156, false, (281271/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [10, 24, 73], ⟨235, true, (49153/125000)⟩⟩, ⟨.polynomial 44, [13, 73, 6], ⟨347, true, (343159/1000000)⟩⟩, ⟨.polynomial 45, [75, 72, 6], ⟨359, true, (85251/200000)⟩⟩, ⟨.polynomial 1, [12, 74, 63], ⟨138, true, (14277/40000)⟩⟩, ⟨.polynomial 46, [7, 72, 62], ⟨139, true, (344351/1000000)⟩⟩, ⟨.polynomial 3, [69, 16, 64], ⟨148, true, (395503/1000000)⟩⟩, ⟨.polynomial 47, [65, 64, 23], ⟨189, true, (1599/5000)⟩⟩, ⟨.polynomial 4, [98, 77, 8, 80, 55], ⟨36, true, (197391/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, true, (197391/1000000)⟩, ⟨189, true, (1599/5000)⟩, ⟨148, true, (395503/1000000)⟩, ⟨139, true, (344351/1000000)⟩, ⟨138, true, (14277/40000)⟩, ⟨359, true, (85251/200000)⟩, ⟨347, true, (343159/1000000)⟩, ⟨235, true, (49153/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, true, (197391/1000000)⟩, ⟨189, true, (1599/5000)⟩, ⟨148, true, (395503/1000000)⟩, ⟨139, true, (344351/1000000)⟩, ⟨138, true, (14277/40000)⟩, ⟨359, true, (85251/200000)⟩, ⟨347, true, (343159/1000000)⟩, ⟨235, true, (49153/125000)⟩, ⟨18, true, (55811/125000)⟩, ⟨39, true, (99677/200000)⟩, ⟨137, true, (158351/1000000)⟩, ⟨156, false, (281271/500000)⟩, ⟨136, true, (6837/40000)⟩, ⟨17, true, (3257/25000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨269, false, (17951/31250)⟩, ⟨145, false, (153/500)⟩, ⟨357, true, (183393/500000)⟩, ⟨278, true, (72787/200000)⟩, ⟨239, true, (431797/1000000)⟩, ⟨78, true, (374079/1000000)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨29, true, (8548926720507/62750000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 17, 24, 27, 28, 29, 38, 40, 41, 42, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [7, 45, 19, 48, 23], ⟨236, true, (137047/1000000)⟩⟩, ⟨.polynomial 49, [53, 13, 52, 49, 25], ⟨346, true, (50559/500000)⟩⟩, ⟨.polynomial 5, [51, 47, 50, 5, 25], ⟨136, true, (43121/250000)⟩⟩, ⟨.polynomial 7, [52, 42, 13, 45, 29], ⟨157, true, (108943/1000000)⟩⟩, ⟨.polynomial 10, [65, 5, 64, 39, 33], ⟨689, true, (33329/250000)⟩⟩, ⟨.polynomial 13, [59, 0, 58, 36, 20], ⟨789, true, (133941/1000000)⟩⟩, ⟨.polynomial 14, [49, 73, 60, 70, 25, 69, 36], ⟨237, true, (125911/500000)⟩⟩, ⟨.polynomial 15, [41, 26, 51, 63, 11, 61, 34], ⟨137, true, (40261/250000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (40261/250000)⟩, ⟨237, true, (125911/500000)⟩, ⟨789, true, (133941/1000000)⟩, ⟨689, true, (33329/250000)⟩, ⟨157, true, (108943/1000000)⟩, ⟨136, true, (43121/250000)⟩, ⟨346, true, (50559/500000)⟩, ⟨236, true, (137047/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [43, 17, 69, 11, 16, 53, 29], ⟨16, true, (142393/500000)⟩⟩, ⟨.polynomial 18, [41, 18, 29, 54, 70, 52, 30], ⟨67, true, (53317/250000)⟩⟩, ⟨.polynomial 50, [68, 55, 24, 29, 67, 15, 35], ⟨256, true, (3571/20000)⟩⟩, ⟨.polynomial 19, [43, 30, 29, 56, 66, 54, 32], ⟨267, true, (196319/1000000)⟩⟩, ⟨.polynomial 20, [10, 46, 59, 14, 18, 47, 34], ⟨467, true, (85309/500000)⟩⟩, ⟨.polynomial 21, [61, 47, 60, 51, 30, 48, 35], ⟨567, true, (198621/1000000)⟩⟩, ⟨.polynomial 22, [62, 15, 59, 52, 19, 49, 36], ⟨569, true, (256783/1000000)⟩⟩, ⟨.polynomial 24, [78, 28, 11], ⟨15, true, (332223/1000000)⟩⟩]
def state10 : List Endpoint := [⟨15, true, (332223/1000000)⟩, ⟨569, true, (256783/1000000)⟩, ⟨567, true, (198621/1000000)⟩, ⟨467, true, (85309/500000)⟩, ⟨267, true, (196319/1000000)⟩, ⟨256, true, (3571/20000)⟩, ⟨67, true, (53317/250000)⟩, ⟨16, true, (142393/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [7, 77, 51], ⟨18, true, (235393/500000)⟩⟩, ⟨.polynomial 26, [7, 78, 49], ⟨78, true, (99817/250000)⟩⟩, ⟨.polynomial 51, [17, 75, 16], ⟨234, true, (66233/200000)⟩⟩, ⟨.polynomial 52, [18, 8, 67], ⟨235, true, (408597/1000000)⟩⟩, ⟨.polynomial 27, [13, 74, 63], ⟨239, true, (218911/500000)⟩⟩, ⟨.polynomial 28, [9, 76, 53], ⟨278, true, (382319/1000000)⟩⟩, ⟨.polynomial 30, [20, 69, 9], ⟨347, true, (5699/15625)⟩⟩, ⟨.polynomial 31, [71, 70, 9], ⟨357, true, (384621/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (384621/1000000)⟩, ⟨347, true, (5699/15625)⟩, ⟨278, true, (382319/1000000)⟩, ⟨239, true, (218911/500000)⟩, ⟨235, true, (408597/1000000)⟩, ⟨234, true, (66233/200000)⟩, ⟨78, true, (99817/250000)⟩, ⟨18, true, (235393/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 32, [72, 69, 9], ⟨359, true, (442783/1000000)⟩⟩, ⟨.polynomial 33, [17, 68, 58], ⟨139, true, (86761/250000)⟩⟩, ⟨.polynomial 35, [22, 12, 62], ⟨156, true, (100141/250000)⟩⟩, ⟨.polynomial 36, [61, 60, 21], ⟨189, true, (319941/1000000)⟩⟩, ⟨.polynomial 53, [9], ⟨123, true, (66233/200000)⟩⟩, ⟨.polynomial 39, [13], ⟨13, true, (332223/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [59, 65, 91, 21, 90, 2], ⟨689, true, (66667/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [46, 62, 85, 19, 84, 0], ⟨789, true, (16743/125000)⟩⟩]
def state12 : List Endpoint := [⟨789, true, (16743/125000)⟩, ⟨689, true, (66667/500000)⟩, ⟨13, true, (332223/1000000)⟩, ⟨123, true, (66233/200000)⟩, ⟨189, true, (319941/1000000)⟩, ⟨156, true, (100141/250000)⟩, ⟨139, true, (86761/250000)⟩, ⟨359, true, (442783/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [59, 0, 86, 10, 98, 15, 94], ⟨17, true, (67321/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [60, 1, 87, 11, 98, 93], ⟨79, true, (157/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [60, 73, 26, 11, 83, 76], ⟨157, true, (109479/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [59, 8, 32, 83, 87, 86], ⟨346, true, (1267/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 1, 28, 12, 86, 77, 38], ⟨478, true, (113711/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [60, 22, 82, 85, 17, 16], ⟨236, true, (70301/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [61, 23, 83, 86, 87, 12], ⟨136, true, (43233/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [50, 75, 25, 4, 103, 9, 39], ⟨37, true, (326419/1000000)⟩⟩]
def state13 : List Endpoint := [⟨37, true, (326419/1000000)⟩, ⟨136, true, (43233/250000)⟩, ⟨236, true, (70301/500000)⟩, ⟨478, true, (113711/500000)⟩, ⟨346, true, (1267/12500)⟩, ⟨157, true, (109479/1000000)⟩, ⟨79, true, (157/1600)⟩, ⟨17, true, (67321/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨37, true, (326419/1000000)⟩, ⟨136, true, (43233/250000)⟩, ⟨236, true, (70301/500000)⟩, ⟨478, true, (113711/500000)⟩, ⟨346, true, (1267/12500)⟩, ⟨157, true, (109479/1000000)⟩, ⟨79, true, (157/1600)⟩, ⟨17, true, (67321/500000)⟩, ⟨789, true, (16743/125000)⟩, ⟨123, true, (66233/200000)⟩, ⟨139, true, (86761/250000)⟩, ⟨359, true, (442783/1000000)⟩, ⟨357, true, (384621/1000000)⟩, ⟨278, true, (382319/1000000)⟩, ⟨235, true, (408597/1000000)⟩, ⟨78, true, (99817/250000)⟩, ⟨18, true, (235393/500000)⟩, ⟨567, true, (198621/1000000)⟩, ⟨467, true, (85309/500000)⟩, ⟨256, true, (3571/20000)⟩, ⟨156, false, (281271/500000)⟩, ⟨456, true, (119933/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨349, false, (79125660428359/125500000000000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨18, false, (44201/62500)⟩, ⟨59, false, (12272370178047/25100000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (113679859841/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (20223390801/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 18, 20, 22, 23, 26, 27, 29, 51, 54, 56, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [20, 37, 17, 5, 14, 9, 2], ⟨237, true, (25219/100000)⟩⟩, ⟨.polynomial 41, [1, 7, 45], ⟨39, true, (64693/125000)⟩⟩, ⟨.polynomial 54, [66, 9, 7], ⟨15, true, (337121/1000000)⟩⟩, ⟨.polynomial 43, [5, 22, 52], ⟨235, true, (51519/125000)⟩⟩, ⟨.polynomial 0, [3, 59, 48], ⟨239, true, (43819/100000)⟩⟩, ⟨.polynomial 44, [9, 53, 23], ⟨347, true, (182489/500000)⟩⟩, ⟨.polynomial 1, [7, 53, 42], ⟨138, true, (89733/250000)⟩⟩, ⟨.polynomial 3, [47, 10, 42], ⟨148, true, (206711/500000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (206711/500000)⟩, ⟨138, true, (89733/250000)⟩, ⟨347, true, (182489/500000)⟩, ⟨239, true, (43819/100000)⟩, ⟨235, true, (51519/125000)⟩, ⟨15, true, (337121/1000000)⟩, ⟨39, true, (64693/125000)⟩, ⟨237, true, (25219/100000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 47, [43, 42, 16], ⟨189, true, (39993/125000)⟩⟩, ⟨.polynomial 4, [74, 55, 7, 58, 34], ⟨36, true, (100287/500000)⟩⟩, ⟨.polynomial 48, [6, 56, 5, 59, 35], ⟨236, true, (141253/1000000)⟩⟩, ⟨.polynomial 49, [64, 12, 63, 60, 37], ⟨346, true, (101429/1000000)⟩⟩, ⟨.polynomial 10, [74, 3, 73, 48, 43], ⟨689, true, (26667/200000)⟩⟩, ⟨.polynomial 14, [57, 80, 68, 78, 8, 77, 45], ⟨237, true, (126519/500000)⟩⟩, ⟨.polynomial 15, [49, 9, 59, 71, 7, 69, 43], ⟨137, true, (16197/100000)⟩⟩, ⟨.polynomial 17, [51, 13, 77, 25, 31, 61, 38], ⟨16, true, (294981/1000000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (294981/1000000)⟩, ⟨137, true, (16197/100000)⟩, ⟨237, true, (126519/500000)⟩, ⟨689, true, (26667/200000)⟩, ⟨346, true, (101429/1000000)⟩, ⟨236, true, (141253/1000000)⟩, ⟨36, true, (100287/500000)⟩, ⟨189, true, (39993/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [49, 14, 31, 62, 78, 60, 39], ⟨67, true, (44613/200000)⟩⟩, ⟨.polynomial 50, [76, 63, 38, 12, 75, 28, 44], ⟨256, true, (45551/250000)⟩⟩, ⟨.polynomial 19, [51, 13, 31, 64, 74, 62, 41], ⟨267, true, (3153/15625)⟩⟩, ⟨.polynomial 20, [7, 54, 67, 11, 13, 55, 43], ⟨467, true, (89377/500000)⟩⟩, ⟨.polynomial 21, [69, 55, 68, 59, 32, 56, 44], ⟨567, true, (40449/200000)⟩⟩, ⟨.polynomial 22, [70, 12, 67, 60, 32, 57, 45], ⟨569, true, (26017/100000)⟩⟩, ⟨.polynomial 25, [6, 84, 58], ⟨18, true, (480981/1000000)⟩⟩, ⟨.polynomial 26, [6, 85, 56], ⟨78, true, (81813/200000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (81813/200000)⟩, ⟨18, true, (480981/1000000)⟩, ⟨569, true, (26017/100000)⟩, ⟨567, true, (40449/200000)⟩, ⟨467, true, (89377/500000)⟩, ⟨267, true, (3153/15625)⟩, ⟨256, true, (45551/250000)⟩, ⟨67, true, (44613/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, true, (81813/200000)⟩, ⟨18, true, (480981/1000000)⟩, ⟨569, true, (26017/100000)⟩, ⟨567, true, (40449/200000)⟩, ⟨467, true, (89377/500000)⟩, ⟨267, true, (3153/15625)⟩, ⟨256, true, (45551/250000)⟩, ⟨137, true, (16197/100000)⟩, ⟨237, true, (126519/500000)⟩, ⟨689, true, (26667/200000)⟩, ⟨346, true, (101429/1000000)⟩, ⟨236, true, (141253/1000000)⟩, ⟨36, true, (100287/500000)⟩, ⟨189, true, (39993/125000)⟩, ⟨148, true, (206711/500000)⟩, ⟨15, true, (337121/1000000)⟩, ⟨79, true, (157/1600)⟩, ⟨789, true, (16743/125000)⟩, ⟨156, false, (281271/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 21, 30, 32, 44, 46, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 86, 87, 88, 89, 90, 92] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [11, 52, 10], ⟨234, true, (167841/500000)⟩⟩, ⟨.polynomial 52, [12, 7, 44], ⟨235, true, (416457/1000000)⟩⟩, ⟨.polynomial 27, [10, 51, 40], ⟨239, true, (219519/500000)⟩⟩, ⟨.polynomial 28, [8, 53, 30], ⟨278, true, (24237/62500)⟩⟩, ⟨.polynomial 30, [14, 46, 8], ⟨347, true, (373183/1000000)⟩⟩, ⟨.polynomial 31, [48, 47, 8], ⟨357, true, (77649/200000)⟩⟩, ⟨.polynomial 32, [49, 46, 8], ⟨359, true, (44617/100000)⟩⟩, ⟨.polynomial 33, [14, 45, 35], ⟨139, true, (34797/100000)⟩⟩]
def state17 : List Endpoint := [⟨139, true, (34797/100000)⟩, ⟨359, true, (44617/100000)⟩, ⟨357, true, (77649/200000)⟩, ⟨347, true, (373183/1000000)⟩, ⟨278, true, (24237/62500)⟩, ⟨239, true, (219519/500000)⟩, ⟨235, true, (416457/1000000)⟩, ⟨234, true, (167841/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 55, [49, 48, 17], ⟨389, true, (63867/200000)⟩⟩, ⟨.polynomial 53, [8], ⟨123, true, (167841/500000)⟩⟩, ⟨.polynomial 39, [25], ⟨13, true, (337121/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [36, 28, 60, 7, 69, 12, 66], ⟨17, true, (27153/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [36, 46, 19, 7, 56, 49], ⟨157, true, (3427/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 0, 20, 7, 58, 49, 27], ⟨478, true, (118363/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 2,3, false⟩, [36, 16, 54, 57, 12, 11], ⟨236, true, (142109/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [37, 17, 55, 58, 59, 7], ⟨136, true, (34617/200000)⟩⟩]
def state18 : List Endpoint := [⟨136, true, (34617/200000)⟩, ⟨236, true, (142109/1000000)⟩, ⟨478, true, (118363/500000)⟩, ⟨157, true, (3427/31250)⟩, ⟨17, true, (27153/200000)⟩, ⟨13, true, (337121/1000000)⟩, ⟨123, true, (167841/500000)⟩, ⟨389, true, (63867/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [34, 47, 19, 3, 73, 5, 28], ⟨37, true, (330561/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [35, 48, 20, 4, 15, 7, 2], ⟨237, true, (257057/1000000)⟩⟩, ⟨.polynomial 41, [1, 34, 56], ⟨39, true, (260843/500000)⟩⟩, ⟨.polynomial 54, [75, 7, 6], ⟨15, true, (338429/1000000)⟩⟩, ⟨.polynomial 0, [2, 69, 58], ⟨239, true, (443057/1000000)⟩⟩, ⟨.polynomial 1, [5, 62, 51], ⟨138, true, (71817/200000)⟩⟩, ⟨.polynomial 3, [56, 8, 51], ⟨148, true, (211363/500000)⟩⟩, ⟨.polynomial 4, [80, 63, 4, 66, 45], ⟨36, true, (100631/500000)⟩⟩]
def state19 : List Endpoint := [⟨36, true, (100631/500000)⟩, ⟨148, true, (211363/500000)⟩, ⟨138, true, (71817/200000)⟩, ⟨239, true, (443057/1000000)⟩, ⟨15, true, (338429/1000000)⟩, ⟨39, true, (260843/500000)⟩, ⟨237, true, (257057/1000000)⟩, ⟨37, true, (330561/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 49, [71, 8, 70, 67, 47], ⟨346, true, (101453/1000000)⟩⟩, ⟨.polynomial 15, [54, 4, 64, 76, 3, 74, 50], ⟨137, true, (162523/1000000)⟩⟩, ⟨.polynomial 17, [56, 7, 80, 18, 27, 66, 46], ⟨16, true, (18647/62500)⟩⟩, ⟨.polynomial 18, [54, 8, 27, 67, 81, 65, 47], ⟨67, true, (7067/31250)⟩⟩, ⟨.polynomial 19, [55, 7, 24, 68, 78, 66, 48], ⟨267, true, (51019/250000)⟩⟩, ⟨.polynomial 20, [4, 58, 71, 6, 24, 59, 50], ⟨467, true, (182317/1000000)⟩⟩, ⟨.polynomial 21, [73, 59, 72, 63, 24, 60, 51], ⟨567, true, (202981/1000000)⟩⟩, ⟨.polynomial 22, [74, 44, 71, 64, 24, 61, 52], ⟨569, true, (130429/500000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (130429/500000)⟩, ⟨567, true, (202981/1000000)⟩, ⟨467, true, (182317/1000000)⟩, ⟨267, true, (51019/250000)⟩, ⟨67, true, (7067/31250)⟩, ⟨16, true, (18647/62500)⟩, ⟨137, true, (162523/1000000)⟩, ⟨346, true, (101453/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨569, true, (130429/500000)⟩, ⟨567, true, (202981/1000000)⟩, ⟨467, true, (182317/1000000)⟩, ⟨267, true, (51019/250000)⟩, ⟨67, true, (7067/31250)⟩, ⟨16, true, (18647/62500)⟩, ⟨137, true, (162523/1000000)⟩, ⟨346, true, (101453/1000000)⟩, ⟨36, true, (100631/500000)⟩, ⟨148, true, (211363/500000)⟩, ⟨239, true, (443057/1000000)⟩, ⟨15, true, (338429/1000000)⟩, ⟨389, true, (63867/200000)⟩, ⟨189, true, (39993/125000)⟩, ⟨79, true, (157/1600)⟩, ⟨789, true, (16743/125000)⟩, ⟨156, false, (281271/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 23, 45, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 25, [5, 51, 28], ⟨18, true, (7568/15625)⟩⟩, ⟨.polynomial 26, [5, 52, 26], ⟨78, true, (25759/62500)⟩⟩, ⟨.polynomial 28, [5, 50, 27], ⟨278, true, (97519/250000)⟩⟩, ⟨.polynomial 30, [10, 43, 5], ⟨347, true, (37677/100000)⟩⟩, ⟨.polynomial 31, [45, 44, 5], ⟨357, true, (388981/1000000)⟩⟩, ⟨.polynomial 32, [46, 43, 5], ⟨359, true, (223429/500000)⟩⟩, ⟨.polynomial 33, [12, 42, 32], ⟨139, true, (348523/1000000)⟩⟩, ⟨.polynomial 39, [18], ⟨13, true, (338429/1000000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (338429/1000000)⟩, ⟨139, true, (348523/1000000)⟩, ⟨359, true, (223429/500000)⟩, ⟨357, true, (388981/1000000)⟩, ⟨347, true, (37677/100000)⟩, ⟨278, true, (97519/250000)⟩, ⟨78, true, (25759/62500)⟩, ⟨18, true, (7568/15625)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [32, 23, 22, 6, 64, 58, 18], ⟨237, true, (129553/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [32, 24, 56, 6, 64, 8, 61], ⟨17, true, (136137/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [32, 42, 16, 6, 52, 45], ⟨157, true, (54887/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [32, 0, 17, 6, 54, 45, 20], ⟨478, true, (241179/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [32, 12, 50, 53, 54, 5], ⟨136, true, (173177/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [29, 42, 14, 2, 67, 5, 21], ⟨37, true, (165769/500000)⟩⟩, ⟨.polynomial 41, [0, 28, 50], ⟨39, true, (522663/1000000)⟩⟩, ⟨.polynomial 54, [68, 5, 4], ⟨15, true, (338911/1000000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (338911/1000000)⟩, ⟨39, true, (522663/1000000)⟩, ⟨37, true, (165769/500000)⟩, ⟨136, true, (173177/1000000)⟩, ⟨478, true, (241179/1000000)⟩, ⟨157, true, (54887/500000)⟩, ⟨17, true, (136137/1000000)⟩, ⟨237, true, (129553/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 0, [7, 63, 52], ⟨239, true, (222553/500000)⟩⟩, ⟨.polynomial 1, [4, 56, 45], ⟨138, true, (359177/1000000)⟩⟩, ⟨.polynomial 3, [50, 6, 45], ⟨148, true, (427179/1000000)⟩⟩, ⟨.polynomial 4, [73, 57, 4, 60, 39], ⟨36, true, (12589/62500)⟩⟩, ⟨.polynomial 49, [65, 7, 64, 61, 41], ⟨346, true, (25367/250000)⟩⟩, ⟨.polynomial 15, [48, 4, 58, 70, 3, 68, 44], ⟨137, true, (162759/1000000)⟩⟩, ⟨.polynomial 17, [50, 7, 73, 15, 21, 60, 40], ⟨16, true, (59887/200000)⟩⟩, ⟨.polynomial 18, [48, 8, 21, 61, 74, 59, 41], ⟨67, true, (1419/6250)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (1419/6250)⟩, ⟨16, true, (59887/200000)⟩, ⟨137, true, (162759/1000000)⟩, ⟨346, true, (25367/250000)⟩, ⟨36, true, (12589/62500)⟩, ⟨148, true, (427179/1000000)⟩, ⟨138, true, (359177/1000000)⟩, ⟨239, true, (222553/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 19, [49, 7, 21, 62, 72, 60, 42], ⟨267, true, (205033/1000000)⟩⟩, ⟨.polynomial 20, [4, 52, 65, 6, 21, 53, 44], ⟨467, true, (183953/1000000)⟩⟩, ⟨.polynomial 21, [67, 53, 66, 57, 21, 54, 45], ⟨567, true, (203131/1000000)⟩⟩, ⟨.polynomial 22, [68, 40, 65, 58, 21, 55, 46], ⟨569, true, (130499/500000)⟩⟩, ⟨.polynomial 25, [5, 79, 56], ⟨18, true, (97087/200000)⟩⟩, ⟨.polynomial 26, [5, 80, 54], ⟨78, true, (5163/12500)⟩⟩, ⟨.polynomial 28, [5, 78, 55], ⟨278, true, (391033/1000000)⟩⟩, ⟨.polynomial 30, [10, 71, 5], ⟨347, true, (378421/1000000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (378421/1000000)⟩, ⟨278, true, (391033/1000000)⟩, ⟨78, true, (5163/12500)⟩, ⟨18, true, (97087/200000)⟩, ⟨569, true, (130499/500000)⟩, ⟨567, true, (203131/1000000)⟩, ⟨467, true, (183953/1000000)⟩, ⟨267, true, (205033/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨347, true, (378421/1000000)⟩, ⟨278, true, (391033/1000000)⟩, ⟨78, true, (5163/12500)⟩, ⟨18, true, (97087/200000)⟩, ⟨569, true, (130499/500000)⟩, ⟨567, true, (203131/1000000)⟩, ⟨137, true, (162759/1000000)⟩, ⟨36, true, (12589/62500)⟩, ⟨148, true, (427179/1000000)⟩, ⟨239, true, (222553/500000)⟩, ⟨15, true, (338911/1000000)⟩, ⟨389, true, (63867/200000)⟩, ⟨189, true, (39993/125000)⟩, ⟨79, true, (157/1600)⟩, ⟨789, true, (16743/125000)⟩, ⟨156, false, (281271/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 10, 12, 13, 15, 16, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 31, [40, 39, 5], ⟨357, true, (389131/1000000)⟩⟩, ⟨.polynomial 32, [41, 38, 5], ⟨359, true, (223499/500000)⟩⟩, ⟨.polynomial 33, [8, 37, 27], ⟨139, true, (348759/1000000)⟩⟩, ⟨.polynomial 39, [13], ⟨13, true, (338911/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [27, 18, 17, 6, 59, 53, 13], ⟨237, true, (130221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [27, 19, 51, 6, 59, 8, 56], ⟨17, true, (2129/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [27, 37, 12, 6, 47, 40], ⟨157, true, (109821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [27, 0, 13, 6, 49, 40, 15], ⟨478, true, (243239/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (243239/1000000)⟩, ⟨157, true, (109821/1000000)⟩, ⟨17, true, (2129/15625)⟩, ⟨237, true, (130221/500000)⟩, ⟨13, true, (338911/1000000)⟩, ⟨139, true, (348759/1000000)⟩, ⟨359, true, (223499/500000)⟩, ⟨357, true, (389131/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [27, 12, 45, 48, 49, 5], ⟨136, true, (173217/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [24, 37, 14, 2, 62, 5, 16], ⟨37, true, (13273/40000)⟩⟩, ⟨.polynomial 41, [0, 23, 45], ⟨39, true, (10459/20000)⟩⟩, ⟨.polynomial 54, [63, 5, 4], ⟨15, true, (339077/1000000)⟩⟩, ⟨.polynomial 0, [7, 58, 47], ⟨239, true, (223221/500000)⟩⟩, ⟨.polynomial 1, [4, 51, 40], ⟨138, true, (359217/1000000)⟩⟩, ⟨.polynomial 3, [45, 6, 40], ⟨148, true, (429239/1000000)⟩⟩, ⟨.polynomial 4, [68, 52, 4, 55, 34], ⟨36, true, (3148/15625)⟩⟩]
def state26 : List Endpoint := [⟨36, true, (3148/15625)⟩, ⟨148, true, (429239/1000000)⟩, ⟨138, true, (359217/1000000)⟩, ⟨239, true, (223221/500000)⟩, ⟨15, true, (339077/1000000)⟩, ⟨39, true, (10459/20000)⟩, ⟨37, true, (13273/40000)⟩, ⟨136, true, (173217/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [60, 7, 59, 56, 36], ⟨346, true, (50737/500000)⟩⟩, ⟨.polynomial 15, [43, 4, 53, 65, 3, 63, 39], ⟨137, true, (162911/1000000)⟩⟩, ⟨.polynomial 17, [45, 7, 68, 15, 21, 55, 35], ⟨16, true, (29979/100000)⟩⟩, ⟨.polynomial 18, [43, 8, 21, 56, 69, 54, 36], ⟨67, true, (227301/1000000)⟩⟩, ⟨.polynomial 19, [44, 7, 21, 57, 67, 55, 37], ⟨267, true, (205539/1000000)⟩⟩, ⟨.polynomial 20, [4, 47, 60, 6, 21, 48, 39], ⟨467, true, (46177/250000)⟩⟩, ⟨.polynomial 21, [62, 48, 61, 52, 21, 49, 40], ⟨567, true, (203161/1000000)⟩⟩, ⟨.polynomial 22, [63, 35, 60, 53, 21, 50, 41], ⟨569, true, (130513/500000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (130513/500000)⟩, ⟨567, true, (203161/1000000)⟩, ⟨467, true, (46177/250000)⟩, ⟨267, true, (205539/1000000)⟩, ⟨67, true, (227301/1000000)⟩, ⟨16, true, (29979/100000)⟩, ⟨137, true, (162911/1000000)⟩, ⟨346, true, (50737/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 25, [5, 74, 51], ⟨18, true, (48579/100000)⟩⟩, ⟨.polynomial 26, [5, 75, 49], ⟨78, true, (413301/1000000)⟩⟩, ⟨.polynomial 28, [5, 73, 50], ⟨278, true, (391539/1000000)⟩⟩, ⟨.polynomial 30, [10, 66, 5], ⟨347, true, (189591/500000)⟩⟩, ⟨.polynomial 31, [68, 67, 5], ⟨357, true, (389161/1000000)⟩⟩, ⟨.polynomial 32, [69, 66, 5], ⟨359, true, (223513/500000)⟩⟩, ⟨.polynomial 33, [12, 65, 55], ⟨139, true, (348911/1000000)⟩⟩, ⟨.polynomial 39, [19], ⟨13, true, (339077/1000000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (339077/1000000)⟩, ⟨139, true, (348911/1000000)⟩, ⟨359, true, (223513/500000)⟩, ⟨357, true, (389161/1000000)⟩, ⟨347, true, (189591/500000)⟩, ⟨278, true, (391539/1000000)⟩, ⟨78, true, (413301/1000000)⟩, ⟨18, true, (48579/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [55, 46, 45, 6, 87, 81, 19], ⟨237, true, (261183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [55, 47, 79, 6, 87, 8, 84], ⟨17, true, (27259/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [55, 65, 16, 6, 75, 68], ⟨157, true, (109851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 66, 17, 7, 5, 67, 64], ⟨579, true, (132483/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 1, 18, 7, 78, 69, 21], ⟨478, true, (15261/62500)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [56, 13, 74, 77, 78, 6], ⟨136, true, (86621/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [53, 66, 15, 3, 91, 6, 22], ⟨37, true, (66383/200000)⟩⟩, ⟨.polynomial 41, [0, 52, 74], ⟨39, true, (3269/6250)⟩⟩]
def state29 : List Endpoint := [⟨39, true, (3269/6250)⟩, ⟨37, true, (66383/200000)⟩, ⟨136, true, (86621/500000)⟩, ⟨478, true, (15261/62500)⟩, ⟨579, true, (132483/1000000)⟩, ⟨157, true, (109851/1000000)⟩, ⟨17, true, (27259/200000)⟩, ⟨237, true, (261183/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨39, true, (3269/6250)⟩, ⟨136, true, (86621/500000)⟩, ⟨478, true, (15261/62500)⟩, ⟨579, true, (132483/1000000)⟩, ⟨157, true, (109851/1000000)⟩, ⟨17, true, (27259/200000)⟩, ⟨237, true, (261183/1000000)⟩, ⟨139, true, (348911/1000000)⟩, ⟨359, true, (223513/500000)⟩, ⟨357, true, (389161/1000000)⟩, ⟨347, true, (189591/500000)⟩, ⟨278, true, (391539/1000000)⟩, ⟨78, true, (413301/1000000)⟩, ⟨18, true, (48579/100000)⟩, ⟨389, true, (63867/200000)⟩, ⟨189, true, (39993/125000)⟩, ⟨79, true, (157/1600)⟩, ⟨789, true, (16743/125000)⟩, ⟨156, false, (281271/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 54, [54, 5, 4], ⟨15, true, (169573/500000)⟩⟩, ⟨.polynomial 0, [7, 49, 38], ⟨239, true, (447183/1000000)⟩⟩, ⟨.polynomial 1, [3, 42, 32], ⟨138, true, (179621/500000)⟩⟩, ⟨.polynomial 3, [37, 5, 32], ⟨148, true, (13443/31250)⟩⟩, ⟨.polynomial 4, [59, 43, 4, 46, 26], ⟨36, true, (201487/1000000)⟩⟩, ⟨.polynomial 49, [51, 6, 50, 47, 28], ⟨346, true, (50739/500000)⟩⟩, ⟨.polynomial 15, [35, 4, 44, 56, 3, 54, 31], ⟨137, true, (32599/200000)⟩⟩, ⟨.polynomial 17, [37, 7, 59, 14, 20, 46, 27], ⟨16, true, (149961/500000)⟩⟩]
def state30 : List Endpoint := [⟨16, true, (149961/500000)⟩, ⟨137, true, (32599/200000)⟩, ⟨346, true, (50739/500000)⟩, ⟨36, true, (201487/1000000)⟩, ⟨148, true, (13443/31250)⟩, ⟨138, true, (179621/500000)⟩, ⟨239, true, (447183/1000000)⟩, ⟨15, true, (169573/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 18, [35, 8, 20, 47, 60, 45, 28], ⟨67, true, (227379/1000000)⟩⟩, ⟨.polynomial 19, [36, 7, 20, 48, 58, 46, 29], ⟨267, true, (41163/200000)⟩⟩, ⟨.polynomial 20, [4, 39, 51, 6, 20, 40, 31], ⟨467, true, (92527/500000)⟩⟩, ⟨.polynomial 21, [53, 40, 52, 44, 20, 41, 32], ⟨567, true, (203167/1000000)⟩⟩, ⟨.polynomial 22, [54, 27, 51, 45, 20, 42, 33], ⟨569, true, (32629/125000)⟩⟩, ⟨.polynomial 25, [5, 65, 43], ⟨18, true, (242961/500000)⟩⟩, ⟨.polynomial 26, [5, 66, 41], ⟨78, true, (413379/1000000)⟩⟩, ⟨.polynomial 28, [5, 64, 42], ⟨278, true, (78363/200000)⟩⟩]
def state31 : List Endpoint := [⟨278, true, (78363/200000)⟩, ⟨78, true, (413379/1000000)⟩, ⟨18, true, (242961/500000)⟩, ⟨569, true, (32629/125000)⟩, ⟨567, true, (203167/1000000)⟩, ⟨467, true, (92527/500000)⟩, ⟨267, true, (41163/200000)⟩, ⟨67, true, (227379/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [10, 57, 5], ⟨347, true, (94883/250000)⟩⟩, ⟨.polynomial 31, [59, 58, 5], ⟨357, true, (389167/1000000)⟩⟩, ⟨.polynomial 32, [60, 57, 5], ⟨359, true, (55879/125000)⟩⟩, ⟨.polynomial 33, [12, 56, 47], ⟨139, true, (69799/200000)⟩⟩, ⟨.polynomial 39, [19], ⟨13, true, (169573/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [47, 38, 37, 6, 78, 72, 19], ⟨237, true, (4087/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [47, 39, 70, 6, 78, 8, 75], ⟨17, true, (13631/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [47, 57, 16, 6, 66, 59], ⟨157, true, (27467/250000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (27467/250000)⟩, ⟨17, true, (13631/100000)⟩, ⟨237, true, (4087/15625)⟩, ⟨13, true, (169573/500000)⟩, ⟨139, true, (69799/200000)⟩, ⟨359, true, (55879/125000)⟩, ⟨357, true, (389167/1000000)⟩, ⟨347, true, (94883/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 0, 17, 6, 68, 59, 20], ⟨478, true, (1223/5000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [47, 12, 64, 67, 68, 5], ⟨136, true, (21657/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [44, 57, 14, 2, 81, 5, 21], ⟨37, true, (331949/1000000)⟩⟩, ⟨.polynomial 41, [0, 43, 64], ⟨39, true, (261537/500000)⟩⟩, ⟨.polynomial 54, [82, 5, 4], ⟨15, true, (169589/500000)⟩⟩, ⟨.polynomial 0, [7, 77, 66], ⟨239, true, (27973/62500)⟩⟩, ⟨.polynomial 1, [4, 70, 60], ⟨138, true, (44907/125000)⟩⟩, ⟨.polynomial 3, [65, 6, 60], ⟨148, true, (2153/5000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (2153/5000)⟩, ⟨138, true, (44907/125000)⟩, ⟨239, true, (27973/62500)⟩, ⟨15, true, (169589/500000)⟩, ⟨39, true, (261537/500000)⟩, ⟨37, true, (331949/1000000)⟩, ⟨136, true, (21657/125000)⟩, ⟨478, true, (1223/5000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨148, true, (2153/5000)⟩, ⟨138, true, (44907/125000)⟩, ⟨239, true, (27973/62500)⟩, ⟨15, true, (169589/500000)⟩, ⟨39, true, (261537/500000)⟩, ⟨136, true, (21657/125000)⟩, ⟨139, true, (69799/200000)⟩, ⟨359, true, (55879/125000)⟩, ⟨357, true, (389167/1000000)⟩, ⟨347, true, (94883/250000)⟩, ⟨278, true, (78363/200000)⟩, ⟨78, true, (413379/1000000)⟩, ⟨18, true, (242961/500000)⟩, ⟨579, true, (132483/1000000)⟩, ⟨389, true, (63867/200000)⟩, ⟨189, true, (39993/125000)⟩, ⟨79, true, (157/1600)⟩, ⟨789, true, (16743/125000)⟩, ⟨156, false, (281271/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨134, false, (416943/500000)⟩, ⟨289, false, (1323580905663/1568750000000)⟩, ⟨89, false, (109004504039391/125500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6472855607/12500000000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (14062501294267/62750000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 6, 12, 13, 14, 15, 16, 17, 18, 35, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [55, 39, 4, 42, 22], ⟨36, true, (50373/250000)⟩⟩, ⟨.polynomial 49, [47, 6, 46, 43, 24], ⟨346, true, (2537/25000)⟩⟩, ⟨.polynomial 15, [31, 4, 40, 52, 3, 50, 27], ⟨137, true, (163039/1000000)⟩⟩, ⟨.polynomial 17, [33, 7, 55, 9, 15, 42, 23], ⟨16, true, (299977/1000000)⟩⟩, ⟨.polynomial 18, [31, 8, 15, 43, 56, 41, 24], ⟨67, true, (56851/250000)⟩⟩, ⟨.polynomial 19, [32, 7, 15, 44, 54, 42, 25], ⟨267, true, (205961/1000000)⟩⟩, ⟨.polynomial 20, [4, 35, 47, 6, 15, 36, 27], ⟨467, true, (46303/250000)⟩⟩, ⟨.polynomial 21, [49, 36, 48, 40, 15, 37, 28], ⟨567, true, (203169/1000000)⟩⟩]
def state34 : List Endpoint := [⟨567, true, (203169/1000000)⟩, ⟨467, true, (46303/250000)⟩, ⟨267, true, (205961/1000000)⟩, ⟨67, true, (56851/250000)⟩, ⟨16, true, (299977/1000000)⟩, ⟨137, true, (163039/1000000)⟩, ⟨346, true, (2537/25000)⟩, ⟨36, true, (50373/250000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 22, [50, 23, 47, 41, 15, 38, 29], ⟨569, true, (261033/1000000)⟩⟩, ⟨.polynomial 25, [5, 61, 39], ⟨18, true, (485977/1000000)⟩⟩, ⟨.polynomial 26, [5, 62, 37], ⟨78, true, (103351/250000)⟩⟩, ⟨.polynomial 28, [5, 60, 38], ⟨278, true, (391961/1000000)⟩⟩, ⟨.polynomial 30, [10, 53, 5], ⟨347, true, (94923/250000)⟩⟩, ⟨.polynomial 31, [55, 54, 5], ⟨357, true, (389169/1000000)⟩⟩, ⟨.polynomial 32, [56, 53, 5], ⟨359, true, (447033/1000000)⟩⟩, ⟨.polynomial 33, [12, 52, 43], ⟨139, true, (349039/1000000)⟩⟩]
def state35 : List Endpoint := [⟨139, true, (349039/1000000)⟩, ⟨359, true, (447033/1000000)⟩, ⟨357, true, (389169/1000000)⟩, ⟨347, true, (94923/250000)⟩, ⟨278, true, (391961/1000000)⟩, ⟨78, true, (103351/250000)⟩, ⟨18, true, (485977/1000000)⟩, ⟨569, true, (261033/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 39, [19], ⟨13, true, (169589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [43, 34, 33, 6, 74, 68, 19], ⟨237, true, (261761/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [43, 35, 66, 6, 74, 8, 71], ⟨17, true, (34079/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 53, 16, 6, 62, 55], ⟨157, true, (109877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [43, 0, 17, 6, 64, 55, 20], ⟨478, true, (244791/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [43, 12, 60, 63, 64, 5], ⟨136, true, (173263/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [40, 53, 14, 2, 77, 5, 21], ⟨37, true, (331963/1000000)⟩⟩, ⟨.polynomial 41, [0, 39, 60], ⟨39, true, (32693/62500)⟩⟩]
def state36 : List Endpoint := [⟨39, true, (32693/62500)⟩, ⟨37, true, (331963/1000000)⟩, ⟨136, true, (173263/1000000)⟩, ⟨478, true, (244791/1000000)⟩, ⟨157, true, (109877/1000000)⟩, ⟨17, true, (34079/250000)⟩, ⟨237, true, (261761/1000000)⟩, ⟨13, true, (169589/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 54, [78, 5, 4], ⟨15, true, (339193/1000000)⟩⟩, ⟨.polynomial 0, [7, 73, 62], ⟨239, true, (447761/1000000)⟩⟩, ⟨.polynomial 1, [4, 66, 56], ⟨138, true, (359263/1000000)⟩⟩, ⟨.polynomial 3, [61, 6, 56], ⟨148, true, (430791/1000000)⟩⟩, ⟨.polynomial 4, [83, 67, 4, 70, 50], ⟨36, true, (40299/200000)⟩⟩, ⟨.polynomial 49, [75, 7, 74, 71, 52], ⟨346, true, (101481/1000000)⟩⟩, ⟨.polynomial 15, [59, 4, 68, 80, 3, 78, 55], ⟨137, true, (163061/1000000)⟩⟩, ⟨.polynomial 17, [61, 7, 83, 15, 21, 70, 51], ⟨16, true, (150001/500000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (150001/500000)⟩, ⟨137, true, (163061/1000000)⟩, ⟨346, true, (101481/1000000)⟩, ⟨36, true, (40299/200000)⟩, ⟨148, true, (430791/1000000)⟩, ⟨138, true, (359263/1000000)⟩, ⟨239, true, (447761/1000000)⟩, ⟨15, true, (339193/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨16, true, (150001/500000)⟩, ⟨137, true, (163061/1000000)⟩, ⟨346, true, (101481/1000000)⟩, ⟨36, true, (40299/200000)⟩, ⟨148, true, (430791/1000000)⟩, ⟨15, true, (339193/1000000)⟩, ⟨359, true, (447033/1000000)⟩, ⟨357, true, (389169/1000000)⟩, ⟨347, true, (94923/250000)⟩, ⟨569, true, (261033/1000000)⟩, ⟨567, true, (203169/1000000)⟩, ⟨579, true, (132483/1000000)⟩, ⟨389, true, (63867/200000)⟩, ⟨79, true, (157/1600)⟩, ⟨156, false, (281271/500000)⟩, ⟨145, false, (153/500)⟩, ⟨389, false, (52836626717707/125500000000000)⟩, ⟨138, false, (1788065703/3906250000)⟩, ⟨359, false, (140523859/251000000)⟩, ⟨135, false, (17311/20000)⟩, ⟨134, false, (416943/500000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (83057/500000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (2689/20000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (43119/62500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 7, 17, 18, 19, 23, 24, 45, 46, 48, 50, 51, 52, 53, 54, 55, 56, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 84, 86, 87, 88, 89] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 20, [2, 23, 34, 4, 8, 24, 17], ⟨467, true, (185283/1000000)⟩⟩, ⟨.polynomial 25, [1, 43, 25], ⟨18, true, (243001/500000)⟩⟩, ⟨.polynomial 30, [4, 36, 1], ⟨347, true, (94941/250000)⟩⟩, ⟨.polynomial 33, [4, 33, 25], ⟨139, true, (349061/1000000)⟩⟩, ⟨.polynomial 39, [9], ⟨13, true, (339193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [25, 32, 6, 2, 41, 34], ⟨157, true, (109881/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [25, 0, 7, 13, 43, 34, 10], ⟨478, true, (244877/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [25, 16, 39, 42, 43, 3], ⟨136, true, (173267/1000000)⟩⟩]
def state38 : List Endpoint := [⟨136, true, (173267/1000000)⟩, ⟨478, true, (244877/1000000)⟩, ⟨157, true, (109881/1000000)⟩, ⟨13, true, (339193/1000000)⟩, ⟨139, true, (349061/1000000)⟩, ⟨347, true, (94941/250000)⟩, ⟨18, true, (243001/500000)⟩, ⟨467, true, (185283/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [22, 33, 18, 2, 52, 3, 11], ⟨37, true, (33197/100000)⟩⟩, ⟨.polynomial 41, [0, 22, 39], ⟨39, true, (104619/200000)⟩⟩, ⟨.polynomial 1, [2, 43, 34], ⟨138, true, (359267/1000000)⟩⟩, ⟨.polynomial 3, [38, 4, 34], ⟨148, true, (430877/1000000)⟩⟩, ⟨.polynomial 4, [56, 44, 2, 47, 30], ⟨36, true, (25187/125000)⟩⟩, ⟨.polynomial 49, [52, 5, 51, 48, 32], ⟨346, true, (50741/500000)⟩⟩, ⟨.polynomial 17, [38, 4, 56, 10, 12, 46, 30], ⟨16, true, (150007/500000)⟩⟩, ⟨.polynomial 20, [1, 38, 49, 3, 12, 39, 32], ⟨467, true, (37063/200000)⟩⟩]
def state39 : List Endpoint := [⟨467, true, (37063/200000)⟩, ⟨16, true, (150007/500000)⟩, ⟨346, true, (50741/500000)⟩, ⟨36, true, (25187/125000)⟩, ⟨148, true, (430877/1000000)⟩, ⟨138, true, (359267/1000000)⟩, ⟨39, true, (104619/200000)⟩, ⟨37, true, (33197/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨467, true, (37063/200000)⟩, ⟨16, true, (150007/500000)⟩, ⟨36, true, (25187/125000)⟩, ⟨138, true, (359267/1000000)⟩, ⟨359, true, (447033/1000000)⟩, ⟨357, true, (389169/1000000)⟩, ⟨579, true, (132483/1000000)⟩, ⟨389, true, (63867/200000)⟩, ⟨145, false, (153/500)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 3, 5, 22, 23, 27, 28, 31, 37, 40, 41, 42, 43, 47, 48, 50, 51, 53, 54, 56, 57, 58, 59, 61, 62] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 25, [1, 22, 10], ⟨18, true, (243007/500000)⟩⟩, ⟨.polynomial 56, [14, 1, 12], ⟨146, true, (74263/200000)⟩⟩]
def state40 : List Endpoint := [⟨146, true, (74263/200000)⟩, ⟨18, true, (243007/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-243007/500000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-63867/200000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-359267/1000000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-447033/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-279/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-74263/200000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-25187/125000),[])]
def factor18 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-389169/1000000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-132483/1000000),[])]
def factor30 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (243007/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((243007/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (63867/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((63867/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (359267/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((359267/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (447033/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((447033/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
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
  · have he := hb (⟨378, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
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
  · have he := hb (⟨146, true, (74263/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((74263/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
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
  · have he := hb (⟨36, true, (25187/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((25187/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (389169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((389169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (132483/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((132483/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((139817/1000000),(331727/1000000)), ((17281/125000),(2449/8000)), ((372533/500000),(400873/500000)), ((32583/50000),(400873/500000)), ((372533/500000),(400873/500000)), ((32583/50000),(20313/25000)), ((658683/1000000),(357113/500000)), ((5747/20000),(376257/1000000)), ((335261/1000000),(210519/500000)), ((156221/250000),(181037/250000)), ((30149/31250),1), ((113261/500000),(144339/500000)), ((76729191/251000000),(368923/1000000)), ((179173/200000),1)]

def box0 : Box := [((63347/500000),(10871/31250)), ((131501/1000000),(2449/8000)), ((43119/62500),(832841/1000000)), ((315543/500000),(416943/500000)), ((43119/62500),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19709/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((449163/500000),1), ((9121/62500),(144339/500000)), ((76729191/251000000),(458313/1000000)), ((217057/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63347/500000)⟩, ⟨1,0,false,(10871/31250)⟩, ⟨2,1,false,(2449/8000)⟩, ⟨3,2,false,(865533/1000000)⟩, ⟨3,10,true,(170867/200000)⟩, ⟨4,2,false,(832841/1000000)⟩, ⟨4,10,true,(449163/500000)⟩, ⟨5,11,true,(9121/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63347/500000),(10871/31250)), ((131501/1000000),(2449/8000)), ((43119/62500),(816069/1000000)), ((128999/200000),(416943/500000)), ((740567/1000000),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(772747/1000000)), ((115509/500000),(19403/40000)), ((40213/125000),(502557/1000000)), ((111617/200000),(74097/100000)), ((230747/250000),1), ((9121/62500),(144339/500000)), ((76729191/251000000),(418517/1000000)), ((108603/125000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(157781/250000)⟩, ⟨7,4,true,(740567/1000000)⟩, ⟨7,12,false,(418517/1000000)⟩, ⟨8,3,true,(128999/200000)⟩, ⟨9,13,true,(108603/125000)⟩, ⟨10,2,false,(816069/1000000)⟩, ⟨10,10,true,(230747/250000)⟩, ⟨11,7,false,(19403/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63347/500000),(10871/31250)), ((131501/1000000),(2449/8000)), ((43119/62500),(816069/1000000)), ((128999/200000),(416943/500000)), ((740567/1000000),(17311/20000)), ((315543/500000),(416943/500000)), ((289189/500000),(372979/500000)), ((51559/200000),(462571/1000000)), ((321827/1000000),(11589/25000)), ((279363/500000),(370443/500000)), ((230747/250000),1), ((9121/62500),(144339/500000)), ((76729191/251000000),(418517/1000000)), ((108603/125000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(462571/1000000)⟩, ⟨13,9,false,(370443/500000)⟩, ⟨14,8,false,(251123/500000)⟩, ⟨14,9,true,(279363/500000)⟩, ⟨15,8,true,(321827/1000000)⟩, ⟨16,6,false,(372979/500000)⟩, ⟨17,7,true,(51559/200000)⟩, ⟨18,8,false,(11589/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((33963/250000),(10871/31250)), ((131501/1000000),(2449/8000)), ((740567/1000000),(816069/1000000)), ((128999/200000),(408891/500000)), ((740567/1000000),(816069/1000000)), ((128999/200000),(408891/500000)), ((592387/1000000),(372979/500000)), ((51559/200000),(52239/125000)), ((321827/1000000),(11589/25000)), ((279363/500000),(370443/500000)), ((230747/250000),1), ((9121/62500),(144339/500000)), ((76729191/251000000),(418517/1000000)), ((108603/125000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(592387/1000000)⟩, ⟨20,7,false,(52239/125000)⟩, ⟨21,5,true,(128999/200000)⟩, ⟨22,2,true,(740567/1000000)⟩, ⟨22,4,false,(816069/1000000)⟩, ⟨23,0,true,(33963/250000)⟩, ⟨24,3,false,(408891/500000)⟩, ⟨25,5,false,(408891/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((68413/500000),(41471/125000)), ((34143/250000),(2449/8000)), ((740567/1000000),(816069/1000000)), ((650637/1000000),(816069/1000000)), ((740567/1000000),(816069/1000000)), ((128999/200000),(408891/500000)), ((592387/1000000),(372979/500000)), ((51559/200000),(52239/125000)), ((321827/1000000),(11589/25000)), ((279363/500000),(370443/500000)), ((934363/1000000),1), ((198641/1000000),(144339/500000)), ((76729191/251000000),(418517/1000000)), ((108603/125000),1)]
def cutGroup4 : List Cut := [⟨26,1,true,(136377/1000000)⟩, ⟨27,3,false,(816069/1000000)⟩, ⟨0,0,true,(68413/500000)⟩, ⟨28,1,true,(34143/250000)⟩, ⟨1,0,false,(41471/125000)⟩, ⟨4,10,true,(934363/1000000)⟩, ⟨5,11,true,(198641/1000000)⟩, ⟨6,3,true,(650637/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((68413/500000),(41471/125000)), ((34143/250000),(2449/8000)), ((740567/1000000),(203989/250000)), ((32561/50000),(816069/1000000)), ((743163/1000000),(816069/1000000)), ((128999/200000),(408891/500000)), ((592387/1000000),(372979/500000)), ((51559/200000),(52239/125000)), ((321827/1000000),(219961/500000)), ((609479/1000000),(370443/500000)), ((190797/200000),1), ((198641/1000000),(144339/500000)), ((76729191/251000000),(92259/250000)), ((445969/500000),1)]
def cutGroup5 : List Cut := [⟨7,4,true,(743163/1000000)⟩, ⟨7,12,false,(92259/250000)⟩, ⟨8,3,true,(32561/50000)⟩, ⟨9,13,true,(445969/500000)⟩, ⟨10,2,false,(203989/250000)⟩, ⟨10,8,false,(219961/500000)⟩, ⟨10,9,true,(609479/1000000)⟩, ⟨10,10,true,(190797/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((68413/500000),(41471/125000)), ((34143/250000),(2449/8000)), ((740567/1000000),(203989/250000)), ((32561/50000),(816069/1000000)), ((743163/1000000),(816069/1000000)), ((128999/200000),(408891/500000)), ((606031/1000000),(180751/250000)), ((272513/1000000),(52239/125000)), ((41581/125000),(426869/1000000)), ((609479/1000000),(724231/1000000)), ((190797/200000),1), ((207263/1000000),(144339/500000)), ((76729191/251000000),(92259/250000)), ((445969/500000),1)]
def cutGroup6 : List Cut := [⟨10,11,true,(207263/1000000)⟩, ⟨29,9,false,(740421/1000000)⟩, ⟨30,6,true,(606031/1000000)⟩, ⟨13,9,false,(724231/1000000)⟩, ⟨31,7,true,(272513/1000000)⟩, ⟨15,8,true,(41581/125000)⟩, ⟨16,6,false,(180751/250000)⟩, ⟨18,8,false,(426869/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((17111/125000),(41471/125000)), ((136593/1000000),(2449/8000)), ((743163/1000000),(203989/250000)), ((32561/50000),(816069/1000000)), ((743163/1000000),(203989/250000)), ((32561/50000),(817741/1000000)), ((641077/1000000),(180751/250000)), ((272513/1000000),(192793/500000)), ((41581/125000),(426869/1000000)), ((609479/1000000),(724231/1000000)), ((190797/200000),1), ((207263/1000000),(144339/500000)), ((76729191/251000000),(92259/250000)), ((445969/500000),1)]
def cutGroup7 : List Cut := [⟨19,6,true,(641077/1000000)⟩, ⟨20,7,false,(192793/500000)⟩, ⟨21,5,true,(32561/50000)⟩, ⟨22,2,true,(743163/1000000)⟩, ⟨22,4,false,(203989/250000)⟩, ⟨23,0,true,(17111/125000)⟩, ⟨25,5,false,(817741/1000000)⟩, ⟨26,1,true,(136593/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((17111/125000),(331727/1000000)), ((136593/1000000),(2449/8000)), ((743163/1000000),(400873/500000)), ((32583/50000),(203989/250000)), ((372533/500000),(203989/250000)), ((32561/50000),(817741/1000000)), ((641077/1000000),(180751/250000)), ((272513/1000000),(192793/500000)), ((41581/125000),(426869/1000000)), ((609479/1000000),(724231/1000000)), ((190797/200000),1), ((207263/1000000),(144339/500000)), ((76729191/251000000),(368923/1000000)), ((179173/200000),1)]
def cutGroup8 : List Cut := [⟨27,3,false,(203989/250000)⟩, ⟨1,0,false,(331727/1000000)⟩, ⟨6,3,true,(130247/200000)⟩, ⟨7,4,true,(372533/500000)⟩, ⟨7,12,false,(368923/1000000)⟩, ⟨8,3,true,(32583/50000)⟩, ⟨9,13,true,(179173/200000)⟩, ⟨10,2,false,(400873/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((17111/125000),(331727/1000000)), ((136593/1000000),(2449/8000)), ((743163/1000000),(400873/500000)), ((32583/50000),(203989/250000)), ((372533/500000),(203989/250000)), ((32561/50000),(817741/1000000)), ((641077/1000000),(357113/500000)), ((5747/20000),(192793/500000)), ((335261/1000000),(210519/500000)), ((156221/250000),(181037/250000)), ((30149/31250),1), ((113261/500000),(144339/500000)), ((76729191/251000000),(368923/1000000)), ((179173/200000),1)]
def cutGroup9 : List Cut := [⟨10,8,false,(210519/500000)⟩, ⟨10,9,true,(156221/250000)⟩, ⟨10,10,true,(30149/31250)⟩, ⟨10,11,true,(113261/500000)⟩, ⟨13,9,false,(181037/250000)⟩, ⟨31,7,true,(5747/20000)⟩, ⟨15,8,true,(335261/1000000)⟩, ⟨16,6,false,(357113/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((139817/1000000),(331727/1000000)), ((136593/1000000),(2449/8000)), ((372533/500000),(400873/500000)), ((32583/50000),(20313/25000)), ((372533/500000),(400873/500000)), ((32583/50000),(20313/25000)), ((658683/1000000),(357113/500000)), ((5747/20000),(376257/1000000)), ((335261/1000000),(210519/500000)), ((156221/250000),(181037/250000)), ((30149/31250),1), ((113261/500000),(144339/500000)), ((76729191/251000000),(368923/1000000)), ((179173/200000),1)]
def cutGroup10 : List Cut := [⟨19,6,true,(658683/1000000)⟩, ⟨20,7,false,(376257/1000000)⟩, ⟨21,5,true,(32583/50000)⟩, ⟨22,2,true,(372533/500000)⟩, ⟨22,4,false,(400873/500000)⟩, ⟨23,0,true,(139817/1000000)⟩, ⟨24,3,false,(20313/25000)⟩, ⟨25,5,false,(20313/25000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨26,1,true,(17281/125000)⟩, ⟨27,3,false,(400873/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state40, e.Holds (areaVars W)) :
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
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  exact coordinate_bounds p hbox hs hstate40


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-182923853299/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-329636439109/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-47630570139/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-44394996133/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-59452228673/200000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-77942321357/250000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-166077129403/1000000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-12050107389/125000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-31771296503/100000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-10513969013/50000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-17807086229/250000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-18263511599/62500000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-189201308699/500000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-81007/250000))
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
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((373826219/20000000000))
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
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((174978497307/6275000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-243587938701/1000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-11427598407459/125500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-79487377533/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1819334257/6250000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((9486152921/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((6006103619/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨156, false, (5549560373/10000000000)⟩, ⟨148, false, (8993806087/15625000000)⟩, ⟨138, false, (105555784107/250000000000)⟩, ⟨359, false, (24901811/50200000)⟩, ⟨18, false, (672703/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (142792892053/250000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (48876835271/250000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (7793048123959/25100000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (372533/500000)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (338401375949/500000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,6) true (5549560373/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((5549560373/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (8993806087/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((8993806087/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (105555784107/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((105555784107/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (24901811/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((24901811/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (672703/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((672703/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (142792892053/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-142792892053/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (48876835271/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-48876835271/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (7793048123959/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-7793048123959/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (372533/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-372533/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (338401375949/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-338401375949/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 6 5 1 7 9
def clause : Clause := [[(-1,[157, 369]), (-1,[179, 356]), (1,[579, 136]), (-1,[159, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 7 9 5 1 6 8
def clause : Clause := [[(1,[156, 789]), (-1,[168, 579]), (-1,[568, 179]), (-1,[158, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [3, 18, 14], ⟨569, false, (310053/1000000)⟩⟩, ⟨.polynomial 1, [3, 16, 10], ⟨136, false, (3691/15625)⟩⟩, ⟨.polynomial 2, [21, 16, 20, 19, 0], ⟨359, true, (207781/500000)⟩⟩, ⟨.polynomial 3, [16, 10, 15, 14, 4], ⟨157, true, (123871/1000000)⟩⟩, ⟨.polynomial 4, [15, 12, 14, 13, 4], ⟨189, true, (302737/1000000)⟩⟩, ⟨.polynomial 5, [3, 4, 23, 13, 19], ⟨156, false, (127137/250000)⟩⟩, ⟨.polynomial 6, [27, 15, 26, 17, 10], ⟨568, true, (17253/100000)⟩⟩, ⟨.polynomial 7, [3, 21, 13, 25, 17, 23, 5], ⟨579, true, (60997/500000)⟩⟩]
def state0 : List Endpoint := [⟨579, true, (60997/500000)⟩, ⟨568, true, (17253/100000)⟩, ⟨156, false, (127137/250000)⟩, ⟨189, true, (302737/1000000)⟩, ⟨157, true, (123871/1000000)⟩, ⟨359, true, (207781/500000)⟩, ⟨136, false, (3691/15625)⟩, ⟨569, false, (310053/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [26, 3, 22, 19, 5, 17, 10], ⟨569, true, (142011/500000)⟩⟩, ⟨.polynomial 9, [18, 1, 2, 15, 20, 14, 3], ⟨789, true, (19789/125000)⟩⟩, ⟨.polynomial 10, [17, 16, 0], ⟨189, true, (43039/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 1,8, false⟩, [14, 2, 25, 29, 13, 22, 0], ⟨168, false, (92271/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, false, (92271/1000000)⟩, ⟨189, true, (43039/125000)⟩, ⟨789, true, (19789/125000)⟩, ⟨569, true, (142011/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  exact false_of_endpoints (index := areaIndex (1,6,8))
    (l := 21) (u := 0) (low := (93/1000)) (high := (92271/1000000))
    hstate1 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(76729191/251000000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(144339/500000),true⟩)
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
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpphl
