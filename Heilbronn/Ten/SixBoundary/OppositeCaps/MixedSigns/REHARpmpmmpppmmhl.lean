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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsRpmpmmpppmmh

/-! The scalar contradiction of the HA/RE route Rpmpmmpppmmhl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmmhl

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

def splitBox : Box := [((31/251),(266629/1000000)), ((31/251),(71553/200000)), ((369457/500000),(220/251)), ((74187017/100400000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((117251/200000),(156699/200000)), ((71329/200000),(110777/200000)), ((881807/1000000),1), ((31/251),(120948109/502000000)), ((31/251),(357519/1000000)), ((881807/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-222826667019/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-43037357/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-128975850263/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-1851720539661/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((590615303069/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-59285911657/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5971772220433/25100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-4233103501861/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-2015718161/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-414639/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-6216341137533/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5292593004389/25100000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-3760353588233/25100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-189999823801239/502000000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1238520876889/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((9136793956697/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6074571034077129/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (42499659733/63001000000)⟩, ⟨158, false, (25215755083/31500500000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (26096421/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨236, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (21605027/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145211971493187/251000000000000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨148, true, (249986945624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (76279/200000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (57997852938697/125500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (478086376569/5020000000000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨128, true, (27070857391847/62750000000000)⟩, ⟨127, true, (59285911657/200000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨249, true, (2843875639907/5020000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (27186977021/200000000000)⟩, ⟨236, true, (34007257227/200000000000)⟩, ⟨235, true, (381149/1000000)⟩, ⟨89, true, (17187993913232323/31500500000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (99682056296201/251000000000000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨37, true, (222826667019/1000000000000)⟩, ⟨36, true, (190351229849/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨34, true, (29027645939769/50200000000000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨27, true, (63757049/630010000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (42499659733/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((42499659733/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25215755083/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25215755083/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (42499659733/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42499659733/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (26096421/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((26096421/50200000))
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
    cap_seed hs (3,4,9) true (25215755083/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25215755083/31500500000))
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
    cap_seed hs (2,7,9) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((33131449/50200000))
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
    cap_seed hs (2,5,1) true (10236753893/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10236753893/12600200000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,7) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (145211971493187/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-145211971493187/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (72445872859/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-72445872859/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,8) true (249986945624399/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-249986945624399/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (76279/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-76279/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (414639/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-414639/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (369457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-369457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (42454858383219/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-42454858383219/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (185467508950449/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-185467508950449/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (57997852938697/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-57997852938697/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,7) false (478086376569/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 7 true
              [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7])] ((-478086376569/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (27070857391847/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-27070857391847/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (59285911657/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-59285911657/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (36284533687099/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-36284533687099/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (2843875639907/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-2843875639907/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (18620929959/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-18620929959/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2363446107/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2363446107/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (27186977021/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-27186977021/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (34007257227/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-34007257227/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (381149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-381149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (17187993913232323/31500500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-17187993913232323/31500500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (4090082557/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-4090082557/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (4177136941281/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-4177136941281/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (99682056296201/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-99682056296201/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (94457/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-94457/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (30590242952423/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-30590242952423/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (222826667019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-222826667019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (190351229849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-190351229849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (369457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-369457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (29027645939769/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-29027645939769/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (63757049/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-63757049/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (6284744917/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-6284744917/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5027797527/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5027797527/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (-1,[34, 247]), (1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,5,1,7,9⟩
def clause : Clause := [[(-1,[158, 789]), (-1,[578, 189]), (1,[589, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (-1,[178, 345]), (1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (-1,[478, 136]), (1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 8 3 5 1 7
def clause : Clause := [[(1,[135, 478]), (-1,[157, 348]), (-1,[137, 458]), (-1,[357, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (1,[679, 135]), (-1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (-1,[457, 128]), (1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 8 3 4 5 7
def clause : Clause := [[(-1,[345, 178]), (-1,[457, 138]), (-1,[357, 148]), (1,[347, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 8 9 3 5 1 7
def clause : Clause := [[(-1,[135, 789]), (-1,[157, 389]), (1,[137, 589]), (-1,[357, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (-1,[247]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    signed_clause hs C77.terms (by simpa [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 67, 54], ⟨234, true, (160967/500000)⟩⟩, ⟨.polynomial 1, [74, 65, 49], ⟨123, true, (89009/250000)⟩⟩, ⟨.polynomial 2, [75, 61, 48], ⟨239, true, (89009/250000)⟩⟩, ⟨.polynomial 3, [63, 62, 36], ⟨279, true, (70309/250000)⟩⟩, ⟨.polynomial 4, [93, 84, 91, 87, 34], ⟨46, true, (52267/500000)⟩⟩, ⟨.polynomial 5, [74, 64, 73, 66, 18], ⟨126, true, (52561/500000)⟩⟩, ⟨.polynomial 6, [94, 59, 91, 63, 37], ⟨358, true, (51281/500000)⟩⟩, ⟨.polynomial 7, [5, 60, 78, 63, 28], ⟨138, true, (15429/100000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (15429/100000)⟩, ⟨358, true, (51281/500000)⟩, ⟨126, true, (52561/500000)⟩, ⟨46, true, (52267/500000)⟩, ⟨279, true, (70309/250000)⟩, ⟨239, true, (89009/250000)⟩, ⟨123, true, (89009/250000)⟩, ⟨234, true, (160967/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [104, 62, 97, 75, 29], ⟨47, true, (54797/500000)⟩⟩, ⟨.polynomial 9, [59, 47, 2, 48, 16], ⟨578, true, (95293/1000000)⟩⟩, ⟨.polynomial 10, [75, 58, 4, 62, 29], ⟨156, true, (199173/1000000)⟩⟩, ⟨.polynomial 11, [80, 48, 72, 55, 23], ⟨149, true, (101141/1000000)⟩⟩, ⟨.polynomial 12, [60, 50, 4, 1, 19], ⟨168, true, (19289/200000)⟩⟩, ⟨.polynomial 13, [65, 48, 61, 50, 15], ⟨139, true, (46353/250000)⟩⟩, ⟨.polynomial 14, [52, 49, 51, 1, 16], ⟨189, true, (30087/200000)⟩⟩, ⟨.polynomial 15, [100, 47, 90, 60, 37], ⟨389, true, (442/3125)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (442/3125)⟩, ⟨189, true, (30087/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨168, true, (19289/200000)⟩, ⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨578, true, (95293/1000000)⟩, ⟨47, true, (54797/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 48, 6, 1, 16], ⟨178, true, (6313/62500)⟩⟩, ⟨.polynomial 17, [65, 98, 52, 106, 3, 12, 44], ⟨369, true, (146207/1000000)⟩⟩, ⟨.polynomial 18, [63, 99, 50, 107, 2, 9, 44], ⟨379, true, (141053/1000000)⟩⟩, ⟨.polynomial 19, [73, 114, 86, 107, 91, 102, 40], ⟨57, true, (86593/500000)⟩⟩, ⟨.polynomial 20, [2, 115, 79, 108, 17, 100, 43], ⟨236, true, (24811/125000)⟩⟩, ⟨.polynomial 20, [3, 116, 80, 109, 18, 101, 39], ⟨59, true, (157049/500000)⟩⟩, ⟨.polynomial 21, [16, 2, 58, 117, 85, 102, 47], ⟨267, true, (24367/250000)⟩⟩, ⟨.polynomial 22, [71, 1, 58, 111, 9, 103, 48], ⟨369, true, (174507/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (174507/1000000)⟩, ⟨267, true, (24367/250000)⟩, ⟨59, true, (157049/500000)⟩, ⟨236, true, (24811/125000)⟩, ⟨57, true, (86593/500000)⟩, ⟨379, true, (141053/1000000)⟩, ⟨369, true, (146207/1000000)⟩, ⟨178, true, (6313/62500)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [112, 91, 74, 120, 110, 94, 45], ⟨57, true, (195563/1000000)⟩⟩, ⟨.polynomial 24, [75, 91, 6, 95, 74, 92, 46], ⟨579, true, (86829/500000)⟩⟩, ⟨.polynomial 25, [9, 25, 71, 95, 18, 93, 40], ⟨137, true, (43783/250000)⟩⟩, ⟨.polynomial 26, [115, 86, 78, 117, 107, 24, 38], ⟨36, true, (97603/500000)⟩⟩, ⟨.polynomial 26, [116, 87, 79, 118, 108, 25, 56], ⟨259, true, (352257/1000000)⟩⟩, ⟨.polynomial 27, [85, 88, 77, 95, 84, 90, 45], ⟨146, true, (22239/100000)⟩⟩, ⟨.polynomial 28, [62, 86, 15, 84, 64, 83, 38], ⟨178, true, (7133/62500)⟩⟩, ⟨.polynomial 29, [127, 81, 98, 119, 123, 88, 51], ⟨47, true, (66251/500000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (66251/500000)⟩, ⟨178, true, (7133/62500)⟩, ⟨146, true, (22239/100000)⟩, ⟨259, true, (352257/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨137, true, (43783/250000)⟩, ⟨579, true, (86829/500000)⟩, ⟨57, true, (195563/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [64, 120, 107, 82, 108, 25, 38], ⟨78, true, (98327/500000)⟩⟩, ⟨.polynomial 31, [102, 83, 96, 90, 100, 85, 53], ⟨147, true, (28893/125000)⟩⟩, ⟨.polynomial 32, [101, 83, 30, 91, 100, 84, 54], ⟨479, true, (81601/500000)⟩⟩, ⟨.polynomial 33, [1, 28, 4, 92, 75, 85, 42], ⟨478, true, (47983/500000)⟩⟩, ⟨.polynomial 34, [68, 88, 21, 86, 70, 29, 42], ⟨178, true, (30627/250000)⟩⟩, ⟨.polynomial 35, [132, 85, 117, 35, 130, 89, 66], ⟨256, true, (45601/250000)⟩⟩, ⟨.polynomial 36, [106, 24, 97, 94, 104, 86, 57], ⟨469, true, (244361/1000000)⟩⟩, ⟨.polynomial 37, [1, 25, 98, 91, 10, 87, 58], ⟨569, true, (205001/1000000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (205001/1000000)⟩, ⟨469, true, (244361/1000000)⟩, ⟨256, true, (45601/250000)⟩, ⟨178, true, (30627/250000)⟩, ⟨478, true, (47983/500000)⟩, ⟨479, true, (81601/500000)⟩, ⟨147, true, (28893/125000)⟩, ⟨78, true, (98327/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (205001/1000000)⟩, ⟨469, true, (244361/1000000)⟩, ⟨256, true, (45601/250000)⟩, ⟨178, true, (30627/250000)⟩, ⟨478, true, (47983/500000)⟩, ⟨479, true, (81601/500000)⟩, ⟨147, true, (28893/125000)⟩, ⟨78, true, (98327/500000)⟩, ⟨47, true, (66251/500000)⟩, ⟨146, true, (22239/100000)⟩, ⟨36, true, (97603/500000)⟩, ⟨137, true, (43783/250000)⟩, ⟨579, true, (86829/500000)⟩, ⟨57, true, (195563/1000000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨267, true, (24367/250000)⟩, ⟨236, true, (24811/125000)⟩, ⟨389, true, (442/3125)⟩, ⟨189, true, (30087/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨138, true, (15429/100000)⟩, ⟨358, true, (51281/500000)⟩, ⟨126, true, (52561/500000)⟩, ⟨123, true, (89009/250000)⟩, ⟨234, true, (160967/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨158, false, (25215755083/31500500000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (26096421/50200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145211971493187/251000000000000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨148, true, (249986945624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (57997852938697/125500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨128, true, (27070857391847/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (381149/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨37, true, (222826667019/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨27, true, (63757049/630010000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 24, 25, 26, 28, 29, 32, 33, 34, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 61, 63, 64, 65, 69, 70, 72, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 101, 102, 107, 109, 110, 111, 114, 117, 118, 119, 120, 122, 123, 124, 125, 126, 128, 130, 131, 132, 133, 134, 135, 136, 137] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [6, 62, 3, 68, 4, 63, 30], ⟨367, true, (109197/1000000)⟩⟩, ⟨.polynomial 39, [62, 21, 52, 70, 18, 7, 31], ⟨379, true, (147171/1000000)⟩⟩, ⟨.polynomial 40, [57, 69, 13, 60, 66, 58, 35], ⟨478, true, (102167/1000000)⟩⟩, ⟨.polynomial 41, [2, 56, 1, 24, 17, 58, 36], ⟨679, true, (25681/250000)⟩⟩, ⟨.polynomial 42, [65, 57, 55, 70, 21, 59, 32], ⟨379, true, (147853/1000000)⟩⟩, ⟨.polynomial 43, [61, 69, 27, 64, 72, 60, 40], ⟨578, true, (24989/250000)⟩⟩, ⟨.polynomial 44, [83, 9, 65, 80, 81, 60, 36], ⟨257, true, (155253/1000000)⟩⟩, ⟨.polynomial 45, [77, 10, 66, 29, 71, 63, 35], ⟨347, true, (47341/500000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (47341/500000)⟩, ⟨257, true, (155253/1000000)⟩, ⟨578, true, (24989/250000)⟩, ⟨379, true, (147853/1000000)⟩, ⟨679, true, (25681/250000)⟩, ⟨478, true, (102167/1000000)⟩, ⟨379, true, (147171/1000000)⟩, ⟨367, true, (109197/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [104, 60, 92, 80, 102, 9, 48], ⟨69, true, (12151/125000)⟩⟩, ⟨.polynomial 47, [35, 12, 85, 70, 34, 6, 44], ⟨278, true, (164899/1000000)⟩⟩, ⟨.polynomial 48, [76, 61, 63, 71, 29, 4, 42], ⟨178, true, (398/3125)⟩⟩, ⟨.polynomial 49, [90, 62, 75, 82, 4, 28, 38], ⟨237, true, (18601/125000)⟩⟩, ⟨.polynomial 50, [78, 63, 67, 29, 76, 30, 39], ⟨137, true, (91683/500000)⟩⟩, ⟨.polynomial 51, [21, 20, 10], ⟨48, true, (431323/1000000)⟩⟩, ⟨.polynomial 52, [97, 5, 14], ⟨59, true, (395209/1000000)⟩⟩, ⟨.polynomial 53, [3, 90, 7], ⟨234, true, (33649/100000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (33649/100000)⟩, ⟨59, true, (395209/1000000)⟩, ⟨48, true, (431323/1000000)⟩, ⟨137, true, (91683/500000)⟩, ⟨237, true, (18601/125000)⟩, ⟨178, true, (398/3125)⟩, ⟨278, true, (164899/1000000)⟩, ⟨69, true, (12151/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [32, 88, 30], ⟨239, true, (93199/200000)⟩⟩, ⟨.polynomial 55, [93, 92, 48], ⟨127, true, (62413/200000)⟩⟩, ⟨.polynomial 56, [20, 90, 18], ⟨259, true, (96081/200000)⟩⟩, ⟨.polynomial 57, [34, 91, 15], ⟨279, true, (36649/125000)⟩⟩, ⟨.polynomial 58, [14, 32, 71], ⟨589, true, (183307/500000)⟩⟩, ⟨.polynomial 59, [4, 57], ⟨237, true, (82679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 86, 35, 110, 8, 89, 80], ⟨478, true, (128897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [72, 86, 104, 33, 108, 93, 83], ⟨456, true, (134119/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (134119/1000000)⟩, ⟨478, true, (128897/1000000)⟩, ⟨237, true, (82679/500000)⟩, ⟨589, true, (183307/500000)⟩, ⟨279, true, (36649/125000)⟩, ⟨259, true, (96081/200000)⟩, ⟨127, true, (62413/200000)⟩, ⟨239, true, (93199/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [72, 45, 105, 107, 120, 101, 100], ⟨246, true, (53773/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [73, 46, 106, 108, 117, 18, 7], ⟨267, true, (139287/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [71, 18, 101, 4, 121, 115, 111], ⟨57, true, (27503/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [72, 19, 102, 5, 29, 92, 3], ⟨567, true, (90287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [73, 20, 103, 6, 101, 47, 48], ⟨179, true, (11413/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [72, 92, 53, 45, 9, 24, 0], ⟨679, true, (144733/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 39, 54, 5, 108, 97, 52], ⟨368, true, (559/5000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [70, 8, 21, 106, 12, 88, 10], ⟨579, true, (12951/62500)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (12951/62500)⟩, ⟨368, true, (559/5000)⟩, ⟨679, true, (144733/1000000)⟩, ⟨179, true, (11413/100000)⟩, ⟨567, true, (90287/500000)⟩, ⟨57, true, (27503/100000)⟩, ⟨267, true, (139287/1000000)⟩, ⟨246, true, (53773/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (12951/62500)⟩, ⟨368, true, (559/5000)⟩, ⟨679, true, (144733/1000000)⟩, ⟨567, true, (90287/500000)⟩, ⟨57, true, (27503/100000)⟩, ⟨267, true, (139287/1000000)⟩, ⟨246, true, (53773/200000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨259, true, (96081/200000)⟩, ⟨239, true, (93199/200000)⟩, ⟨234, true, (33649/100000)⟩, ⟨59, true, (395209/1000000)⟩, ⟨137, true, (91683/500000)⟩, ⟨178, true, (398/3125)⟩, ⟨347, true, (47341/500000)⟩, ⟨578, true, (24989/250000)⟩, ⟨379, true, (147853/1000000)⟩, ⟨469, true, (244361/1000000)⟩, ⟨479, true, (81601/500000)⟩, ⟨146, true, (22239/100000)⟩, ⟨36, true, (97603/500000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨236, true, (24811/125000)⟩, ⟨389, true, (442/3125)⟩, ⟨139, true, (46353/250000)⟩, ⟨138, true, (15429/100000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨148, true, (249986945624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 13, 15, 16, 17, 19, 21, 24, 26, 27, 33, 37, 41, 42, 46, 48, 49, 51, 54, 55, 59, 61, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [33, 17, 63, 6, 80, 72, 69], ⟨16, true, (133243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [34, 18, 64, 7, 67, 65], ⟨126, true, (111809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [32, 20, 18, 16, 58, 21, 49], ⟨167, true, (58449/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [32, 52, 15, 60, 65, 64], ⟨347, true, (1303/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 53, 16, 61, 63, 56, 54], ⟨478, true, (13597/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [33, 51, 23, 0, 87, 83, 82], ⟨27, true, (121399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [34, 52, 24, 1, 16, 74, 15], ⟨237, true, (201749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [35, 53, 25, 2, 68, 32, 31], ⟨137, true, (6029/25000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (6029/25000)⟩, ⟨237, true, (201749/1000000)⟩, ⟨27, true, (121399/1000000)⟩, ⟨478, true, (13597/100000)⟩, ⟨347, true, (1303/12500)⟩, ⟨167, true, (58449/500000)⟩, ⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [36, 54, 26, 3, 68, 9, 29], ⟨367, true, (83661/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [36, 55, 9, 24, 85, 84, 83], ⟨37, true, (125929/500000)⟩⟩, ⟨.polynomial 60, [30, 9, 66], ⟨13, true, (421449/1000000)⟩⟩, ⟨.polynomial 0, [4, 76, 7], ⟨234, true, (398989/1000000)⟩⟩, ⟨.polynomial 1, [34, 10, 68], ⟨123, true, (403297/1000000)⟩⟩, ⟨.polynomial 61, [19, 76, 30], ⟨249, true, (303113/500000)⟩⟩, ⟨.polynomial 62, [12, 19, 11], ⟨127, true, (183997/500000)⟩⟩, ⟨.polynomial 3, [20, 78, 17], ⟨279, true, (18851/50000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (18851/50000)⟩, ⟨127, true, (183997/500000)⟩, ⟨249, true, (303113/500000)⟩, ⟨123, true, (403297/1000000)⟩, ⟨234, true, (398989/1000000)⟩, ⟨13, true, (421449/1000000)⟩, ⟨37, true, (125929/500000)⟩, ⟨367, true, (83661/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [73, 7, 19], ⟨356, true, (6889/15625)⟩⟩, ⟨.polynomial 64, [74, 33, 17], ⟨359, true, (448069/1000000)⟩⟩, ⟨.polynomial 7, [5, 77, 86, 79, 58], ⟨138, true, (3219/20000)⟩⟩, ⟨.polynomial 65, [81, 11, 80, 76, 48], ⟨347, true, (112383/1000000)⟩⟩, ⟨.polynomial 66, [24, 46, 90, 77, 65], ⟨578, true, (102813/1000000)⟩⟩, ⟨.polynomial 67, [87, 77, 19, 82, 59], ⟨146, true, (229301/1000000)⟩⟩, ⟨.polynomial 68, [83, 70, 46, 76, 51], ⟨149, true, (6533/62500)⟩⟩, ⟨.polynomial 20, [44, 104, 86, 99, 32, 94, 64], ⟨236, true, (111269/500000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (111269/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨146, true, (229301/1000000)⟩, ⟨578, true, (102813/1000000)⟩, ⟨347, true, (112383/1000000)⟩, ⟨138, true, (3219/20000)⟩, ⟨359, true, (448069/1000000)⟩, ⟨356, true, (6889/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [80, 35, 71, 100, 48, 95, 67], ⟨369, true, (185937/1000000)⟩⟩, ⟨.polynomial 69, [80, 36, 71, 101, 48, 29, 67], ⟨379, true, (164717/1000000)⟩⟩, ⟨.polynomial 26, [102, 89, 9, 103, 97, 35, 58], ⟨36, true, (26573/125000)⟩⟩, ⟨.polynomial 70, [85, 90, 83, 35, 10, 91, 63], ⟨156, true, (53591/250000)⟩⟩, ⟨.polynomial 31, [94, 85, 13, 90, 93, 86, 67], ⟨147, true, (121441/500000)⟩⟩, ⟨.polynomial 32, [94, 11, 13, 91, 15, 86, 68], ⟨479, true, (192053/1000000)⟩⟩, ⟨.polynomial 35, [111, 86, 101, 17, 109, 88, 74], ⟨256, true, (23633/125000)⟩⟩, ⟨.polynomial 71, [110, 55, 94, 20, 108, 87, 69], ⟨69, true, (5043/50000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (5043/50000)⟩, ⟨256, true, (23633/125000)⟩, ⟨479, true, (192053/1000000)⟩, ⟨147, true, (121441/500000)⟩, ⟨156, true, (53591/250000)⟩, ⟨36, true, (26573/125000)⟩, ⟨379, true, (164717/1000000)⟩, ⟨369, true, (185937/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [99, 24, 85, 19, 97, 90, 63], ⟨257, true, (86401/500000)⟩⟩, ⟨.polynomial 36, [39, 57, 96, 94, 19, 89, 71], ⟨469, true, (132539/500000)⟩⟩, ⟨.polynomial 37, [3, 58, 97, 92, 42, 90, 72], ⟨569, true, (224929/1000000)⟩⟩, ⟨.polynomial 47, [23, 48, 101, 90, 22, 30, 66], ⟨278, true, (9947/50000)⟩⟩, ⟨.polynomial 73, [97, 82, 13, 91, 60, 31, 66], ⟨178, true, (32371/250000)⟩⟩, ⟨.polynomial 74, [10, 5, 12], ⟨39, true, (499381/1000000)⟩⟩, ⟨.polynomial 75, [109, 37, 10], ⟨15, true, (440607/1000000)⟩⟩, ⟨.polynomial 52, [110, 7, 4], ⟨59, true, (418789/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (418789/1000000)⟩, ⟨15, true, (440607/1000000)⟩, ⟨39, true, (499381/1000000)⟩, ⟨178, true, (32371/250000)⟩, ⟨278, true, (9947/50000)⟩, ⟨569, true, (224929/1000000)⟩, ⟨469, true, (132539/500000)⟩, ⟨257, true, (86401/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (418789/1000000)⟩, ⟨15, true, (440607/1000000)⟩, ⟨39, true, (499381/1000000)⟩, ⟨178, true, (32371/250000)⟩, ⟨278, true, (9947/50000)⟩, ⟨569, true, (224929/1000000)⟩, ⟨469, true, (132539/500000)⟩, ⟨257, true, (86401/500000)⟩, ⟨256, true, (23633/125000)⟩, ⟨479, true, (192053/1000000)⟩, ⟨147, true, (121441/500000)⟩, ⟨156, true, (53591/250000)⟩, ⟨36, true, (26573/125000)⟩, ⟨379, true, (164717/1000000)⟩, ⟨369, true, (185937/1000000)⟩, ⟨236, true, (111269/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨146, true, (229301/1000000)⟩, ⟨578, true, (102813/1000000)⟩, ⟨347, true, (112383/1000000)⟩, ⟨138, true, (3219/20000)⟩, ⟨356, true, (6889/15625)⟩, ⟨279, true, (18851/50000)⟩, ⟨127, true, (183997/500000)⟩, ⟨37, true, (125929/500000)⟩, ⟨137, true, (6029/25000)⟩, ⟨237, true, (201749/1000000)⟩, ⟨27, true, (121399/1000000)⟩, ⟨478, true, (13597/100000)⟩, ⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (12951/62500)⟩, ⟨57, true, (27503/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 30, 32, 33, 34, 35, 38, 39, 40, 44, 47, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 115, 116, 117, 119, 120, 121, 122, 123] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 53, [26, 72, 19], ⟨234, true, (101783/250000)⟩⟩, ⟨.polynomial 54, [16, 71, 15], ⟨239, true, (20059/40000)⟩⟩, ⟨.polynomial 56, [10, 72, 7], ⟨259, true, (506993/1000000)⟩⟩, ⟨.polynomial 76, [13, 31, 6], ⟨148, true, (31771/62500)⟩⟩, ⟨.polynomial 58, [22, 35, 59], ⟨589, true, (403029/1000000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (440607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 70, 38, 30, 82, 40, 63], ⟨179, true, (121997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [59, 18, 37, 85, 93, 81, 80], ⟨246, true, (13457/50000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (13457/50000)⟩, ⟨179, true, (121997/1000000)⟩, ⟨13, true, (440607/1000000)⟩, ⟨589, true, (403029/1000000)⟩, ⟨148, true, (31771/62500)⟩, ⟨259, true, (506993/1000000)⟩, ⟨239, true, (20059/40000)⟩, ⟨234, true, (101783/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [60, 19, 38, 86, 35, 15, 31], ⟨267, true, (41631/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [58, 28, 81, 35, 94, 90, 88], ⟨57, true, (34381/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [59, 29, 82, 36, 18, 31, 43], ⟨567, true, (186703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 74, 40, 26, 33, 24, 4], ⟨679, true, (165169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [57, 26, 82, 27, 96, 6, 88], ⟨16, true, (33983/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 30, 42, 5, 88, 79, 33], ⟨368, true, (22773/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [57, 42, 18, 86, 11, 73, 9], ⟨579, true, (27747/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 21, 85, 7, 88, 86], ⟨126, true, (27961/250000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (27961/250000)⟩, ⟨579, true, (27747/125000)⟩, ⟨368, true, (22773/200000)⟩, ⟨16, true, (33983/250000)⟩, ⟨679, true, (165169/1000000)⟩, ⟨567, true, (186703/1000000)⟩, ⟨57, true, (34381/125000)⟩, ⟨267, true, (41631/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [56, 26, 41, 35, 103, 102, 100], ⟨27, true, (61153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 26, 30, 36, 80, 34, 73], ⟨167, true, (60523/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 76, 43, 82, 84, 78, 14], ⟨478, true, (137069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [56, 74, 28, 0, 18, 94, 17], ⟨237, true, (27413/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [57, 75, 29, 1, 88, 40, 54], ⟨137, true, (245599/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [58, 76, 30, 2, 88, 7, 35], ⟨367, true, (171107/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 77, 7, 40, 103, 102, 24], ⟨37, true, (255273/1000000)⟩⟩, ⟨.polynomial 60, [35, 10, 86], ⟨13, true, (110379/250000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (110379/250000)⟩, ⟨37, true, (255273/1000000)⟩, ⟨367, true, (171107/1000000)⟩, ⟨137, true, (245599/1000000)⟩, ⟨237, true, (27413/125000)⟩, ⟨478, true, (137069/1000000)⟩, ⟨167, true, (60523/500000)⟩, ⟨27, true, (61153/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (110379/250000)⟩, ⟨37, true, (255273/1000000)⟩, ⟨367, true, (171107/1000000)⟩, ⟨137, true, (245599/1000000)⟩, ⟨237, true, (27413/125000)⟩, ⟨478, true, (137069/1000000)⟩, ⟨167, true, (60523/500000)⟩, ⟨27, true, (61153/500000)⟩, ⟨126, true, (27961/250000)⟩, ⟨579, true, (27747/125000)⟩, ⟨16, true, (33983/250000)⟩, ⟨679, true, (165169/1000000)⟩, ⟨567, true, (186703/1000000)⟩, ⟨57, true, (34381/125000)⟩, ⟨267, true, (41631/250000)⟩, ⟨246, true, (13457/50000)⟩, ⟨259, true, (506993/1000000)⟩, ⟨239, true, (20059/40000)⟩, ⟨59, true, (418789/1000000)⟩, ⟨469, true, (132539/500000)⟩, ⟨379, true, (164717/1000000)⟩, ⟨369, true, (185937/1000000)⟩, ⟨236, true, (111269/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨347, true, (112383/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 21, 22, 24, 30, 37, 38, 39, 40, 43, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 0, [4, 64, 24], ⟨234, true, (424687/1000000)⟩⟩, ⟨.polynomial 1, [23, 9, 56], ⟨123, true, (213691/500000)⟩⟩, ⟨.polynomial 61, [17, 64, 21], ⟨249, true, (313609/500000)⟩⟩, ⟨.polynomial 62, [11, 17, 9], ⟨127, true, (199707/500000)⟩⟩, ⟨.polynomial 3, [18, 66, 15], ⟨279, true, (424693/1000000)⟩⟩, ⟨.polynomial 63, [61, 7, 17], ⟨356, true, (45081/100000)⟩⟩, ⟨.polynomial 64, [62, 26, 15], ⟨359, true, (479693/1000000)⟩⟩, ⟨.polynomial 7, [5, 65, 74, 67, 48], ⟨138, true, (20543/125000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (20543/125000)⟩, ⟨359, true, (479693/1000000)⟩, ⟨356, true, (45081/100000)⟩, ⟨279, true, (424693/1000000)⟩, ⟨127, true, (199707/500000)⟩, ⟨249, true, (313609/500000)⟩, ⟨123, true, (213691/500000)⟩, ⟨234, true, (424687/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 78, [75, 28, 25, 62, 46], ⟨389, true, (2971/20000)⟩⟩, ⟨.polynomial 65, [70, 12, 69, 65, 39], ⟨347, true, (113009/1000000)⟩⟩, ⟨.polynomial 66, [23, 37, 79, 66, 56], ⟨578, true, (3213/31250)⟩⟩, ⟨.polynomial 20, [32, 87, 73, 83, 28, 81, 53], ⟨236, true, (14437/62500)⟩⟩, ⟨.polynomial 22, [67, 30, 60, 84, 38, 82, 56], ⟨369, true, (9463/50000)⟩⟩, ⟨.polynomial 69, [67, 31, 60, 85, 4, 26, 56], ⟨379, true, (169453/1000000)⟩⟩, ⟨.polynomial 26, [86, 76, 8, 87, 84, 31, 47], ⟨36, true, (273/1250)⟩⟩, ⟨.polynomial 27, [75, 77, 70, 12, 74, 78, 52], ⟨146, true, (3592/15625)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (3592/15625)⟩, ⟨36, true, (273/1250)⟩, ⟨379, true, (169453/1000000)⟩, ⟨369, true, (9463/50000)⟩, ⟨236, true, (14437/62500)⟩, ⟨578, true, (3213/31250)⟩, ⟨347, true, (113009/1000000)⟩, ⟨389, true, (2971/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 70, [73, 78, 71, 32, 10, 79, 53], ⟨156, true, (109541/500000)⟩⟩, ⟨.polynomial 31, [82, 73, 13, 78, 81, 74, 57], ⟨147, true, (49607/200000)⟩⟩, ⟨.polynomial 32, [82, 11, 13, 79, 15, 74, 58], ⟨479, true, (20637/100000)⟩⟩, ⟨.polynomial 35, [95, 74, 89, 17, 93, 76, 64], ⟨256, true, (192457/1000000)⟩⟩, ⟨.polynomial 71, [94, 46, 82, 20, 93, 75, 59], ⟨69, true, (103687/1000000)⟩⟩, ⟨.polynomial 72, [87, 24, 74, 19, 85, 78, 53], ⟨257, true, (44077/250000)⟩⟩, ⟨.polynomial 36, [37, 48, 84, 82, 19, 77, 61], ⟨469, true, (268113/1000000)⟩⟩, ⟨.polynomial 37, [3, 49, 85, 80, 39, 78, 62], ⟨569, true, (229629/1000000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (229629/1000000)⟩, ⟨469, true, (268113/1000000)⟩, ⟨257, true, (44077/250000)⟩, ⟨69, true, (103687/1000000)⟩, ⟨256, true, (192457/1000000)⟩, ⟨479, true, (20637/100000)⟩, ⟨147, true, (49607/200000)⟩, ⟨156, true, (109541/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [23, 71, 21, 78, 41, 29, 55], ⟨278, true, (104039/500000)⟩⟩, ⟨.polynomial 73, [85, 72, 48, 79, 51, 30, 56], ⟨178, true, (64869/500000)⟩⟩, ⟨.polynomial 75, [96, 36, 9], ⟨15, true, (224007/500000)⟩⟩, ⟨.polynomial 52, [97, 6, 3], ⟨59, true, (106579/250000)⟩⟩, ⟨.polynomial 53, [32, 92, 18], ⟨234, true, (425313/1000000)⟩⟩, ⟨.polynomial 54, [17, 91, 16], ⟨239, true, (128313/250000)⟩⟩, ⟨.polynomial 56, [10, 92, 6], ⟨259, true, (257543/500000)⟩⟩, ⟨.polynomial 76, [13, 36, 5], ⟨148, true, (257421/500000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (257421/500000)⟩, ⟨259, true, (257543/500000)⟩, ⟨239, true, (128313/250000)⟩, ⟨234, true, (425313/1000000)⟩, ⟨59, true, (106579/250000)⟩, ⟨15, true, (224007/500000)⟩, ⟨178, true, (64869/500000)⟩, ⟨278, true, (104039/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [21, 41, 79], ⟨589, true, (6528/15625)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (224007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 90, 47, 35, 102, 60, 83], ⟨179, true, (121999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [79, 18, 45, 105, 112, 101, 100], ⟨246, true, (134613/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [78, 12, 15, 106, 43, 14, 31], ⟨267, true, (173399/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [78, 27, 101, 41, 113, 109, 108], ⟨57, true, (275049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [79, 28, 102, 42, 18, 32, 63], ⟨567, true, (188733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [78, 94, 47, 27, 34, 25, 4], ⟨679, true, (172693/1000000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (172693/1000000)⟩, ⟨567, true, (188733/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨267, true, (173399/1000000)⟩, ⟨246, true, (134613/500000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨13, true, (224007/500000)⟩, ⟨589, true, (6528/15625)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨679, true, (172693/1000000)⟩, ⟨567, true, (188733/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨267, true, (173399/1000000)⟩, ⟨246, true, (134613/500000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨13, true, (224007/500000)⟩, ⟨589, true, (6528/15625)⟩, ⟨148, true, (257421/500000)⟩, ⟨259, true, (257543/500000)⟩, ⟨239, true, (128313/250000)⟩, ⟨234, true, (425313/1000000)⟩, ⟨59, true, (106579/250000)⟩, ⟨178, true, (64869/500000)⟩, ⟨278, true, (104039/500000)⟩, ⟨469, true, (268113/1000000)⟩, ⟨479, true, (20637/100000)⟩, ⟨147, true, (49607/200000)⟩, ⟨146, true, (3592/15625)⟩, ⟨36, true, (273/1250)⟩, ⟨379, true, (169453/1000000)⟩, ⟨369, true, (9463/50000)⟩, ⟨236, true, (14437/62500)⟩, ⟨578, true, (3213/31250)⟩, ⟨347, true, (113009/1000000)⟩, ⟨138, true, (20543/125000)⟩, ⟨356, true, (45081/100000)⟩, ⟨137, true, (245599/1000000)⟩, ⟨478, true, (137069/1000000)⟩, ⟨126, true, (27961/250000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 34, 43, 45, 48, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 21, 66, 22, 77, 6, 72], ⟨16, true, (136847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [43, 19, 30, 5, 72, 63, 26], ⟨368, true, (57457/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [43, 30, 16, 70, 11, 57, 9], ⟨579, true, (226427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [43, 18, 69, 7, 72, 70], ⟨126, true, (55927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [42, 21, 31, 28, 84, 83, 81], ⟨27, true, (24569/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 21, 25, 29, 64, 23, 58], ⟨167, true, (121977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 60, 33, 66, 68, 62, 14], ⟨478, true, (137759/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [42, 59, 23, 0, 18, 78, 17], ⟨237, true, (112317/500000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (112317/500000)⟩, ⟨478, true, (137759/1000000)⟩, ⟨167, true, (121977/1000000)⟩, ⟨27, true, (24569/200000)⟩, ⟨126, true, (55927/500000)⟩, ⟨579, true, (226427/1000000)⟩, ⟨368, true, (57457/500000)⟩, ⟨16, true, (136847/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [43, 60, 24, 1, 72, 33, 40], ⟨137, true, (247857/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 61, 6, 32, 35, 7, 30], ⟨367, true, (21569/125000)⟩⟩, ⟨.polynomial 60, [29, 9, 69], ⟨13, true, (448247/1000000)⟩⟩, ⟨.polynomial 0, [3, 79, 35], ⟨234, true, (430643/1000000)⟩⟩, ⟨.polynomial 1, [34, 8, 71], ⟨123, true, (217923/500000)⟩⟩, ⟨.polynomial 61, [17, 79, 28], ⟨249, true, (630339/1000000)⟩⟩, ⟨.polynomial 62, [10, 17, 8], ⟨127, true, (40723/100000)⟩⟩, ⟨.polynomial 3, [18, 81, 15], ⟨279, true, (109773/250000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (109773/250000)⟩, ⟨127, true, (40723/100000)⟩, ⟨249, true, (630339/1000000)⟩, ⟨123, true, (217923/500000)⟩, ⟨234, true, (430643/1000000)⟩, ⟨13, true, (448247/1000000)⟩, ⟨367, true, (21569/125000)⟩, ⟨137, true, (247857/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [76, 6, 17], ⟨356, true, (90857/200000)⟩⟩, ⟨.polynomial 64, [77, 37, 14], ⟨359, true, (6111/12500)⟩⟩, ⟨.polynomial 80, [35, 11, 31], ⟨148, true, (128883/250000)⟩⟩, ⟨.polynomial 7, [6, 81, 90, 83, 66], ⟨138, true, (165537/1000000)⟩⟩, ⟨.polynomial 78, [91, 40, 30, 78, 64], ⟨389, true, (19029/125000)⟩⟩, ⟨.polynomial 65, [86, 12, 85, 81, 57], ⟨347, true, (113327/1000000)⟩⟩, ⟨.polynomial 20, [43, 100, 88, 96, 32, 95, 70], ⟨236, true, (233657/1000000)⟩⟩, ⟨.polynomial 22, [82, 35, 76, 97, 55, 96, 73], ⟨369, true, (2379/12500)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (2379/12500)⟩, ⟨236, true, (233657/1000000)⟩, ⟨347, true, (113327/1000000)⟩, ⟨389, true, (19029/125000)⟩, ⟨138, true, (165537/1000000)⟩, ⟨148, true, (128883/250000)⟩, ⟨359, true, (6111/12500)⟩, ⟨356, true, (90857/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 69, [82, 36, 76, 98, 3, 26, 73], ⟨379, true, (171407/1000000)⟩⟩, ⟨.polynomial 26, [99, 91, 8, 100, 98, 35, 64], ⟨36, true, (220357/1000000)⟩⟩, ⟨.polynomial 27, [90, 92, 85, 12, 89, 93, 69], ⟨146, true, (230273/1000000)⟩⟩, ⟨.polynomial 70, [88, 93, 86, 36, 10, 94, 70], ⟨156, true, (27573/125000)⟩⟩, ⟨.polynomial 31, [97, 88, 13, 93, 96, 89, 74], ⟨147, true, (249317/1000000)⟩⟩, ⟨.polynomial 32, [97, 11, 13, 94, 15, 89, 75], ⟨479, true, (52563/250000)⟩⟩, ⟨.polynomial 35, [108, 89, 103, 17, 106, 91, 81], ⟨256, true, (3873/20000)⟩⟩, ⟨.polynomial 71, [107, 63, 97, 20, 106, 90, 76], ⟨69, true, (26159/250000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (26159/250000)⟩, ⟨256, true, (3873/20000)⟩, ⟨479, true, (52563/250000)⟩, ⟨147, true, (249317/1000000)⟩, ⟨156, true, (27573/125000)⟩, ⟨146, true, (230273/1000000)⟩, ⟨36, true, (220357/1000000)⟩, ⟨379, true, (171407/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨69, true, (26159/250000)⟩, ⟨256, true, (3873/20000)⟩, ⟨479, true, (52563/250000)⟩, ⟨147, true, (249317/1000000)⟩, ⟨156, true, (27573/125000)⟩, ⟨146, true, (230273/1000000)⟩, ⟨36, true, (220357/1000000)⟩, ⟨379, true, (171407/1000000)⟩, ⟨369, true, (2379/12500)⟩, ⟨236, true, (233657/1000000)⟩, ⟨347, true, (113327/1000000)⟩, ⟨138, true, (165537/1000000)⟩, ⟨148, true, (128883/250000)⟩, ⟨356, true, (90857/200000)⟩, ⟨279, true, (109773/250000)⟩, ⟨249, true, (630339/1000000)⟩, ⟨123, true, (217923/500000)⟩, ⟨234, true, (430643/1000000)⟩, ⟨137, true, (247857/1000000)⟩, ⟨237, true, (112317/500000)⟩, ⟨478, true, (137759/1000000)⟩, ⟨27, true, (24569/200000)⟩, ⟨126, true, (55927/500000)⟩, ⟨579, true, (226427/1000000)⟩, ⟨16, true, (136847/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨246, true, (134613/500000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨259, true, (257543/500000)⟩, ⟨239, true, (128313/250000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 23, 24, 25, 27, 28, 29, 31, 34, 36, 37, 41, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [70, 18, 57, 16, 68, 61, 38], ⟨257, true, (177689/1000000)⟩⟩, ⟨.polynomial 36, [27, 33, 67, 65, 16, 60, 46], ⟨469, true, (268577/1000000)⟩⟩, ⟨.polynomial 37, [3, 34, 68, 63, 30, 61, 47], ⟨569, true, (46221/200000)⟩⟩, ⟨.polynomial 43, [15, 63, 14, 60, 65, 57, 41], ⟨578, true, (103011/1000000)⟩⟩, ⟨.polynomial 79, [21, 56, 19, 62, 33, 24, 41], ⟨278, true, (211591/1000000)⟩⟩, ⟨.polynomial 73, [69, 57, 35, 63, 37, 25, 42], ⟨178, true, (64949/500000)⟩⟩, ⟨.polynomial 75, [79, 30, 10], ⟨15, true, (450431/1000000)⟩⟩, ⟨.polynomial 52, [80, 7, 4], ⟨59, true, (428741/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (428741/1000000)⟩, ⟨15, true, (450431/1000000)⟩, ⟨178, true, (64949/500000)⟩, ⟨278, true, (211591/1000000)⟩, ⟨578, true, (103011/1000000)⟩, ⟨569, true, (46221/200000)⟩, ⟨469, true, (268577/1000000)⟩, ⟨257, true, (177689/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [27, 76, 18], ⟨234, true, (430961/1000000)⟩⟩, ⟨.polynomial 54, [18, 75, 17], ⟨239, true, (516977/1000000)⟩⟩, ⟨.polynomial 56, [11, 76, 7], ⟨259, true, (103551/200000)⟩⟩, ⟨.polynomial 76, [14, 31, 5], ⟨148, true, (258487/500000)⟩⟩, ⟨.polynomial 58, [8, 35, 64], ⟨589, true, (211219/500000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (450431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [64, 18, 38, 87, 93, 84, 83], ⟨246, true, (269253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [63, 12, 15, 88, 36, 14, 29], ⟨267, true, (88051/500000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (88051/500000)⟩, ⟨246, true, (269253/1000000)⟩, ⟨13, true, (450431/1000000)⟩, ⟨589, true, (211219/500000)⟩, ⟨148, true, (258487/500000)⟩, ⟨259, true, (103551/200000)⟩, ⟨239, true, (516977/1000000)⟩, ⟨234, true, (430961/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [63, 26, 84, 35, 17, 29, 47], ⟨567, true, (11841/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 76, 39, 26, 31, 24, 44], ⟨679, true, (87527/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 26, 84, 27, 95, 4, 90], ⟨16, true, (27429/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 24, 41, 4, 90, 81, 30], ⟨368, true, (57641/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [61, 40, 15, 88, 9, 75, 7], ⟨579, true, (2851/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 19, 87, 6, 90, 88], ⟨126, true, (55929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [60, 25, 40, 32, 102, 101, 99], ⟨27, true, (123119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 25, 30, 33, 82, 28, 76], ⟨167, true, (61197/500000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (61197/500000)⟩, ⟨27, true, (123119/1000000)⟩, ⟨126, true, (55929/500000)⟩, ⟨579, true, (2851/12500)⟩, ⟨368, true, (57641/500000)⟩, ⟨16, true, (27429/200000)⟩, ⟨679, true, (87527/500000)⟩, ⟨567, true, (11841/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 78, 42, 84, 86, 80, 12], ⟨478, true, (27597/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [60, 77, 27, 0, 16, 96, 15], ⟨237, true, (45263/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [61, 78, 28, 1, 90, 37, 58], ⟨137, true, (248649/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 79, 6, 23, 40, 7, 35], ⟨367, true, (43369/250000)⟩⟩, ⟨.polynomial 60, [34, 9, 87], ⟨13, true, (225251/500000)⟩⟩, ⟨.polynomial 0, [3, 97, 39], ⟨234, true, (216321/500000)⟩⟩, ⟨.polynomial 1, [39, 8, 89], ⟨123, true, (87703/200000)⟩⟩, ⟨.polynomial 81, [99, 26, 6], ⟨248, true, (27661/62500)⟩⟩]
def state29 : List Endpoint := [⟨248, true, (27661/62500)⟩, ⟨123, true, (87703/200000)⟩, ⟨234, true, (216321/500000)⟩, ⟨13, true, (225251/500000)⟩, ⟨367, true, (43369/250000)⟩, ⟨137, true, (248649/1000000)⟩, ⟨237, true, (45263/200000)⟩, ⟨478, true, (27597/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨248, true, (27661/62500)⟩, ⟨123, true, (87703/200000)⟩, ⟨234, true, (216321/500000)⟩, ⟨13, true, (225251/500000)⟩, ⟨367, true, (43369/250000)⟩, ⟨137, true, (248649/1000000)⟩, ⟨237, true, (45263/200000)⟩, ⟨478, true, (27597/200000)⟩, ⟨167, true, (61197/500000)⟩, ⟨27, true, (123119/1000000)⟩, ⟨126, true, (55929/500000)⟩, ⟨579, true, (2851/12500)⟩, ⟨16, true, (27429/200000)⟩, ⟨679, true, (87527/500000)⟩, ⟨567, true, (11841/62500)⟩, ⟨267, true, (88051/500000)⟩, ⟨246, true, (269253/1000000)⟩, ⟨259, true, (103551/200000)⟩, ⟨239, true, (516977/1000000)⟩, ⟨59, true, (428741/1000000)⟩, ⟨469, true, (268577/1000000)⟩, ⟨379, true, (171407/1000000)⟩, ⟨369, true, (2379/12500)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 22, 24, 30, 39, 40, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [16, 61, 20], ⟨249, true, (63083/100000)⟩⟩, ⟨.polynomial 62, [11, 16, 9], ⟨127, true, (205177/500000)⟩⟩, ⟨.polynomial 3, [17, 63, 15], ⟨279, true, (111039/250000)⟩⟩, ⟨.polynomial 63, [58, 7, 17], ⟨356, true, (113983/250000)⟩⟩, ⟨.polynomial 64, [59, 25, 15], ⟨359, true, (492487/1000000)⟩⟩, ⟨.polynomial 7, [6, 62, 71, 64, 47], ⟨138, true, (165913/1000000)⟩⟩, ⟨.polynomial 78, [72, 27, 24, 59, 45], ⟨389, true, (153499/1000000)⟩⟩, ⟨.polynomial 65, [67, 12, 66, 62, 38], ⟨347, true, (113439/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (113439/1000000)⟩, ⟨389, true, (153499/1000000)⟩, ⟨138, true, (165913/1000000)⟩, ⟨359, true, (492487/1000000)⟩, ⟨356, true, (113983/250000)⟩, ⟨279, true, (111039/250000)⟩, ⟨127, true, (205177/500000)⟩, ⟨249, true, (63083/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [30, 81, 69, 77, 26, 76, 51], ⟨236, true, (117251/500000)⟩⟩, ⟨.polynomial 22, [63, 28, 57, 78, 36, 77, 54], ⟨369, true, (95331/500000)⟩⟩, ⟨.polynomial 69, [63, 29, 57, 79, 3, 33, 54], ⟨379, true, (86031/500000)⟩⟩, ⟨.polynomial 82, [66, 11, 64, 76, 39, 74, 53], ⟨578, true, (103247/1000000)⟩⟩, ⟨.polynomial 26, [81, 73, 8, 82, 80, 30, 46], ⟨36, true, (3454/15625)⟩⟩, ⟨.polynomial 27, [72, 74, 67, 12, 71, 75, 51], ⟨146, true, (115167/500000)⟩⟩, ⟨.polynomial 70, [70, 75, 68, 31, 10, 76, 52], ⟨156, true, (6911/31250)⟩⟩, ⟨.polynomial 31, [79, 70, 13, 75, 78, 71, 56], ⟨147, true, (24983/100000)⟩⟩]
def state31 : List Endpoint := [⟨147, true, (24983/100000)⟩, ⟨156, true, (6911/31250)⟩, ⟨146, true, (115167/500000)⟩, ⟨36, true, (3454/15625)⟩, ⟨578, true, (103247/1000000)⟩, ⟨379, true, (86031/500000)⟩, ⟨369, true, (95331/500000)⟩, ⟨236, true, (117251/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [79, 11, 13, 76, 15, 71, 57], ⟨479, true, (211589/1000000)⟩⟩, ⟨.polynomial 35, [90, 71, 85, 18, 88, 73, 63], ⟨256, true, (97013/500000)⟩⟩, ⟨.polynomial 71, [89, 45, 79, 21, 88, 72, 58], ⟨69, true, (104953/1000000)⟩⟩, ⟨.polynomial 72, [84, 24, 71, 20, 82, 75, 52], ⟨257, true, (89071/500000)⟩⟩, ⟨.polynomial 36, [36, 47, 81, 79, 19, 74, 60], ⟨469, true, (134327/500000)⟩⟩, ⟨.polynomial 37, [3, 48, 82, 77, 38, 75, 61], ⟨569, true, (115793/500000)⟩⟩, ⟨.polynomial 79, [24, 69, 21, 75, 40, 29, 54], ⟨278, true, (212667/1000000)⟩⟩, ⟨.polynomial 73, [82, 70, 48, 76, 50, 30, 55], ⟨178, true, (129951/1000000)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (129951/1000000)⟩, ⟨278, true, (212667/1000000)⟩, ⟨569, true, (115793/500000)⟩, ⟨469, true, (134327/500000)⟩, ⟨257, true, (89071/500000)⟩, ⟨69, true, (104953/1000000)⟩, ⟨256, true, (97013/500000)⟩, ⟨479, true, (211589/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 75, [92, 36, 9], ⟨15, true, (451297/1000000)⟩⟩, ⟨.polynomial 52, [93, 6, 3], ⟨59, true, (429539/1000000)⟩⟩, ⟨.polynomial 53, [32, 89, 18], ⟨234, true, (216377/500000)⟩⟩, ⟨.polynomial 54, [18, 88, 17], ⟨239, true, (129541/250000)⟩⟩, ⟨.polynomial 56, [10, 89, 6], ⟨259, true, (129653/250000)⟩⟩, ⟨.polynomial 76, [13, 36, 5], ⟨148, true, (258883/500000)⟩⟩, ⟨.polynomial 58, [18, 41, 77], ⟨589, true, (424327/1000000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (451297/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (451297/1000000)⟩, ⟨589, true, (424327/1000000)⟩, ⟨148, true, (258883/500000)⟩, ⟨259, true, (129653/250000)⟩, ⟨239, true, (129541/250000)⟩, ⟨234, true, (216377/500000)⟩, ⟨59, true, (429539/1000000)⟩, ⟨15, true, (451297/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [77, 17, 44, 100, 106, 97, 96], ⟨246, true, (269263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [76, 11, 14, 101, 42, 13, 30], ⟨267, true, (88553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [76, 26, 97, 40, 16, 30, 60], ⟨567, true, (94881/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [75, 89, 45, 26, 32, 24, 59], ⟨679, true, (175879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 26, 97, 27, 108, 4, 103], ⟨16, true, (34313/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 23, 47, 4, 103, 94, 31], ⟨368, true, (115399/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [74, 45, 15, 101, 9, 88, 7], ⟨579, true, (228671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [74, 18, 100, 6, 103, 101], ⟨126, true, (111859/1000000)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (111859/1000000)⟩, ⟨579, true, (228671/1000000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨16, true, (34313/250000)⟩, ⟨679, true, (175879/1000000)⟩, ⟨567, true, (94881/500000)⟩, ⟨267, true, (88553/500000)⟩, ⟨246, true, (269263/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨126, true, (111859/1000000)⟩, ⟨579, true, (228671/1000000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨16, true, (34313/250000)⟩, ⟨679, true, (175879/1000000)⟩, ⟨567, true, (94881/500000)⟩, ⟨267, true, (88553/500000)⟩, ⟨246, true, (269263/1000000)⟩, ⟨148, true, (258883/500000)⟩, ⟨259, true, (129653/250000)⟩, ⟨239, true, (129541/250000)⟩, ⟨234, true, (216377/500000)⟩, ⟨59, true, (429539/1000000)⟩, ⟨278, true, (212667/1000000)⟩, ⟨469, true, (134327/500000)⟩, ⟨479, true, (211589/1000000)⟩, ⟨147, true, (24983/100000)⟩, ⟨146, true, (115167/500000)⟩, ⟨36, true, (3454/15625)⟩, ⟨578, true, (103247/1000000)⟩, ⟨379, true, (86031/500000)⟩, ⟨369, true, (95331/500000)⟩, ⟨236, true, (117251/500000)⟩, ⟨347, true, (113439/1000000)⟩, ⟨138, true, (165913/1000000)⟩, ⟨356, true, (113983/250000)⟩, ⟨137, true, (248649/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 19, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 36, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [37, 16, 26, 23, 78, 77, 75], ⟨27, true, (7701/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 16, 21, 24, 58, 18, 52], ⟨167, true, (122519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 54, 28, 60, 62, 56, 10], ⟨478, true, (138069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [37, 53, 18, 0, 14, 72, 13], ⟨237, true, (113429/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [38, 54, 19, 1, 66, 28, 35], ⟨137, true, (248899/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 55, 6, 24, 30, 7, 26], ⟨367, true, (21733/125000)⟩⟩, ⟨.polynomial 60, [24, 9, 63], ⟨13, true, (112827/250000)⟩⟩, ⟨.polynomial 0, [3, 73, 30], ⟨234, true, (433297/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (433297/1000000)⟩, ⟨13, true, (112827/250000)⟩, ⟨367, true, (21733/125000)⟩, ⟨137, true, (248899/1000000)⟩, ⟨237, true, (113429/500000)⟩, ⟨478, true, (138069/1000000)⟩, ⟨167, true, (122519/1000000)⟩, ⟨27, true, (7701/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 1, [30, 8, 65], ⟨123, true, (439361/1000000)⟩⟩, ⟨.polynomial 81, [75, 22, 6], ⟨248, true, (55467/125000)⟩⟩, ⟨.polynomial 61, [17, 74, 24], ⟨249, true, (630917/1000000)⟩⟩, ⟨.polynomial 62, [11, 17, 9], ⟨127, true, (102871/250000)⟩⟩, ⟨.polynomial 3, [18, 76, 16], ⟨279, true, (89197/200000)⟩⟩, ⟨.polynomial 63, [71, 7, 18], ⟨356, true, (228313/500000)⟩⟩, ⟨.polynomial 64, [72, 34, 15], ⟨359, true, (493733/1000000)⟩⟩, ⟨.polynomial 7, [6, 75, 84, 77, 60], ⟨138, true, (10377/62500)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (10377/62500)⟩, ⟨359, true, (493733/1000000)⟩, ⟨356, true, (228313/500000)⟩, ⟨279, true, (89197/200000)⟩, ⟨127, true, (102871/250000)⟩, ⟨249, true, (630917/1000000)⟩, ⟨248, true, (55467/125000)⟩, ⟨123, true, (439361/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 78, [85, 36, 26, 72, 58], ⟨389, true, (153909/1000000)⟩⟩, ⟨.polynomial 65, [80, 12, 79, 75, 52], ⟨347, true, (56737/500000)⟩⟩, ⟨.polynomial 20, [39, 94, 82, 90, 28, 89, 64], ⟨236, true, (58693/250000)⟩⟩, ⟨.polynomial 22, [76, 31, 70, 91, 50, 90, 67], ⟨369, true, (95387/500000)⟩⟩, ⟨.polynomial 69, [76, 32, 70, 92, 3, 47, 67], ⟨379, true, (6891/40000)⟩⟩, ⟨.polynomial 82, [79, 11, 77, 89, 53, 87, 66], ⟨578, true, (10341/100000)⟩⟩, ⟨.polynomial 27, [84, 86, 79, 11, 83, 87, 63], ⟨146, true, (28793/125000)⟩⟩, ⟨.polynomial 70, [82, 87, 80, 32, 9, 88, 64], ⟨156, true, (110679/500000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (110679/500000)⟩, ⟨146, true, (28793/125000)⟩, ⟨578, true, (10341/100000)⟩, ⟨379, true, (6891/40000)⟩, ⟨369, true, (95387/500000)⟩, ⟨236, true, (58693/250000)⟩, ⟨347, true, (56737/500000)⟩, ⟨389, true, (153909/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [91, 82, 12, 87, 90, 83, 68], ⟨147, true, (50003/200000)⟩⟩, ⟨.polynomial 32, [91, 10, 12, 88, 14, 83, 69], ⟨479, true, (106027/500000)⟩⟩, ⟨.polynomial 35, [102, 83, 97, 17, 100, 85, 75], ⟨256, true, (38829/200000)⟩⟩, ⟨.polynomial 71, [101, 58, 91, 20, 100, 84, 70], ⟨69, true, (105067/1000000)⟩⟩, ⟨.polynomial 72, [96, 23, 83, 19, 94, 87, 65], ⟨257, true, (35657/200000)⟩⟩, ⟨.polynomial 36, [36, 60, 93, 91, 18, 86, 72], ⟨469, true, (268669/1000000)⟩⟩, ⟨.polynomial 37, [3, 61, 94, 89, 39, 87, 73], ⟨569, true, (231741/1000000)⟩⟩, ⟨.polynomial 79, [23, 81, 20, 87, 41, 28, 67], ⟨278, true, (213013/1000000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (213013/1000000)⟩, ⟨569, true, (231741/1000000)⟩, ⟨469, true, (268669/1000000)⟩, ⟨257, true, (35657/200000)⟩, ⟨69, true, (105067/1000000)⟩, ⟨256, true, (38829/200000)⟩, ⟨479, true, (106027/500000)⟩, ⟨147, true, (50003/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨278, true, (213013/1000000)⟩, ⟨569, true, (231741/1000000)⟩, ⟨469, true, (268669/1000000)⟩, ⟨257, true, (35657/200000)⟩, ⟨69, true, (105067/1000000)⟩, ⟨256, true, (38829/200000)⟩, ⟨479, true, (106027/500000)⟩, ⟨147, true, (50003/200000)⟩, ⟨156, true, (110679/500000)⟩, ⟨146, true, (28793/125000)⟩, ⟨578, true, (10341/100000)⟩, ⟨379, true, (6891/40000)⟩, ⟨369, true, (95387/500000)⟩, ⟨236, true, (58693/250000)⟩, ⟨347, true, (56737/500000)⟩, ⟨138, true, (10377/62500)⟩, ⟨356, true, (228313/500000)⟩, ⟨279, true, (89197/200000)⟩, ⟨137, true, (248899/1000000)⟩, ⟨237, true, (113429/500000)⟩, ⟨478, true, (138069/1000000)⟩, ⟨27, true, (7701/62500)⟩, ⟨126, true, (111859/1000000)⟩, ⟨579, true, (228671/1000000)⟩, ⟨16, true, (34313/250000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 27, 28, 29, 31, 32, 33, 35, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [60, 48, 27, 54, 29, 20, 34], ⟨178, true, (12997/100000)⟩⟩, ⟨.polynomial 75, [70, 25, 9], ⟨15, true, (45161/100000)⟩⟩, ⟨.polynomial 52, [71, 6, 3], ⟨59, true, (26863/62500)⟩⟩, ⟨.polynomial 53, [22, 67, 17], ⟨234, true, (108333/250000)⟩⟩, ⟨.polynomial 83, [17, 26, 59], ⟨123, true, (439631/1000000)⟩⟩, ⟨.polynomial 54, [18, 67, 17], ⟨239, true, (259273/500000)⟩⟩, ⟨.polynomial 56, [11, 68, 7], ⟨259, true, (259443/500000)⟩⟩, ⟨.polynomial 76, [14, 27, 6], ⟨148, true, (259027/500000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (259027/500000)⟩, ⟨259, true, (259443/500000)⟩, ⟨239, true, (259273/500000)⟩, ⟨123, true, (439631/1000000)⟩, ⟨234, true, (108333/250000)⟩, ⟨59, true, (26863/62500)⟩, ⟨15, true, (45161/100000)⟩, ⟨178, true, (12997/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [18, 31, 56], ⟨589, true, (425081/1000000)⟩⟩, ⟨.polynomial 77, [7], ⟨13, true, (45161/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [56, 18, 34, 79, 85, 76, 75], ⟨246, true, (269267/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [55, 12, 15, 80, 32, 14, 28], ⟨267, true, (22183/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [55, 26, 76, 31, 17, 28, 40], ⟨567, true, (47471/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 68, 35, 26, 30, 24, 39], ⟨679, true, (176173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 26, 76, 27, 87, 4, 82], ⟨16, true, (137291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 24, 37, 4, 82, 73, 30], ⟨368, true, (28859/250000)⟩⟩]
def state40 : List Endpoint := [⟨368, true, (28859/250000)⟩, ⟨16, true, (137291/1000000)⟩, ⟨679, true, (176173/1000000)⟩, ⟨567, true, (47471/250000)⟩, ⟨267, true, (22183/125000)⟩, ⟨246, true, (269267/1000000)⟩, ⟨13, true, (45161/100000)⟩, ⟨589, true, (425081/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [53, 36, 16, 80, 9, 67, 7], ⟨579, true, (28611/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 24, 35, 31, 93, 92, 90], ⟨27, true, (61623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 24, 29, 32, 73, 27, 67], ⟨167, true, (61279/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 69, 37, 75, 77, 71, 11], ⟨478, true, (1381/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [52, 68, 26, 0, 16, 87, 14], ⟨237, true, (45407/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 69, 27, 1, 81, 36, 50], ⟨137, true, (124489/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 70, 5, 32, 38, 6, 34], ⟨367, true, (87011/500000)⟩⟩, ⟨.polynomial 0, [2, 87, 37], ⟨234, true, (433509/1000000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (433509/1000000)⟩, ⟨367, true, (87011/500000)⟩, ⟨137, true, (124489/500000)⟩, ⟨237, true, (45407/200000)⟩, ⟨478, true, (1381/10000)⟩, ⟨167, true, (61279/500000)⟩, ⟨27, true, (61623/500000)⟩, ⟨579, true, (28611/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 81, [88, 24, 4], ⟨248, true, (444113/1000000)⟩⟩, ⟨.polynomial 61, [14, 87, 27], ⟨249, true, (78867/125000)⟩⟩, ⟨.polynomial 62, [48, 14, 7], ⟨127, true, (411881/1000000)⟩⟩, ⟨.polynomial 3, [15, 89, 13], ⟨279, true, (446637/1000000)⟩⟩, ⟨.polynomial 63, [84, 5, 15], ⟨356, true, (228453/500000)⟩⟩, ⟨.polynomial 64, [85, 40, 12], ⟨359, true, (494163/1000000)⟩⟩, ⟨.polynomial 7, [25, 88, 97, 90, 73], ⟨138, true, (16607/100000)⟩⟩, ⟨.polynomial 78, [98, 42, 25, 85, 71], ⟨389, true, (77021/500000)⟩⟩]
def state42 : List Endpoint := [⟨389, true, (77021/500000)⟩, ⟨138, true, (16607/100000)⟩, ⟨359, true, (494163/1000000)⟩, ⟨356, true, (228453/500000)⟩, ⟨279, true, (446637/1000000)⟩, ⟨127, true, (411881/1000000)⟩, ⟨249, true, (78867/125000)⟩, ⟨248, true, (444113/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨389, true, (77021/500000)⟩, ⟨138, true, (16607/100000)⟩, ⟨359, true, (494163/1000000)⟩, ⟨356, true, (228453/500000)⟩, ⟨279, true, (446637/1000000)⟩, ⟨127, true, (411881/1000000)⟩, ⟨249, true, (78867/125000)⟩, ⟨248, true, (444113/1000000)⟩, ⟨234, true, (433509/1000000)⟩, ⟨137, true, (124489/500000)⟩, ⟨237, true, (45407/200000)⟩, ⟨478, true, (1381/10000)⟩, ⟨27, true, (61623/500000)⟩, ⟨579, true, (28611/125000)⟩, ⟨16, true, (137291/1000000)⟩, ⟨246, true, (269267/1000000)⟩, ⟨13, true, (45161/100000)⟩, ⟨259, true, (259443/500000)⟩, ⟨239, true, (259273/500000)⟩, ⟨123, true, (439631/1000000)⟩, ⟨59, true, (26863/62500)⟩, ⟨369, true, (95387/500000)⟩, ⟨126, true, (111859/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 21, 22, 25, 26, 27, 29, 44, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [59, 9, 58, 54, 31], ⟨347, true, (22697/200000)⟩⟩, ⟨.polynomial 20, [22, 73, 61, 69, 19, 68, 43], ⟨236, true, (11743/50000)⟩⟩, ⟨.polynomial 22, [55, 22, 49, 70, 29, 69, 46], ⟨369, true, (47703/250000)⟩⟩, ⟨.polynomial 69, [55, 23, 49, 71, 3, 26, 46], ⟨379, true, (86173/500000)⟩⟩, ⟨.polynomial 82, [58, 11, 56, 68, 32, 66, 45], ⟨578, true, (103463/1000000)⟩⟩, ⟨.polynomial 27, [63, 65, 58, 11, 62, 66, 42], ⟨146, true, (230347/1000000)⟩⟩, ⟨.polynomial 70, [61, 66, 59, 23, 9, 67, 43], ⟨156, true, (27679/125000)⟩⟩, ⟨.polynomial 31, [70, 61, 12, 66, 69, 62, 47], ⟨147, true, (1563/6250)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (1563/6250)⟩, ⟨156, true, (27679/125000)⟩, ⟨146, true, (230347/1000000)⟩, ⟨578, true, (103463/1000000)⟩, ⟨379, true, (86173/500000)⟩, ⟨369, true, (47703/250000)⟩, ⟨236, true, (11743/50000)⟩, ⟨347, true, (22697/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [70, 10, 12, 67, 14, 62, 48], ⟨479, true, (26527/125000)⟩⟩, ⟨.polynomial 35, [81, 62, 76, 28, 79, 64, 54], ⟨256, true, (194183/1000000)⟩⟩, ⟨.polynomial 71, [80, 37, 70, 26, 79, 63, 49], ⟨69, true, (10511/100000)⟩⟩, ⟨.polynomial 72, [75, 20, 62, 30, 73, 66, 44], ⟨257, true, (17833/100000)⟩⟩, ⟨.polynomial 36, [27, 39, 72, 70, 18, 65, 51], ⟨469, true, (268673/1000000)⟩⟩, ⟨.polynomial 37, [3, 40, 73, 68, 30, 66, 52], ⟨569, true, (23179/100000)⟩⟩, ⟨.polynomial 79, [22, 60, 20, 66, 32, 25, 46], ⟨278, true, (341/1600)⟩⟩, ⟨.polynomial 73, [73, 61, 40, 67, 42, 26, 47], ⟨178, true, (129977/1000000)⟩⟩]
def state44 : List Endpoint := [⟨178, true, (129977/1000000)⟩, ⟨278, true, (341/1600)⟩, ⟨569, true, (23179/100000)⟩, ⟨469, true, (268673/1000000)⟩, ⟨257, true, (17833/100000)⟩, ⟨69, true, (10511/100000)⟩, ⟨256, true, (194183/1000000)⟩, ⟨479, true, (26527/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [83, 30, 9], ⟨15, true, (451723/1000000)⟩⟩, ⟨.polynomial 52, [84, 6, 3], ⟨59, true, (4299/10000)⟩⟩, ⟨.polynomial 53, [28, 80, 17], ⟨234, true, (5419/12500)⟩⟩, ⟨.polynomial 83, [17, 41, 72], ⟨123, true, (439719/1000000)⟩⟩, ⟨.polynomial 54, [18, 80, 17], ⟨239, true, (32417/62500)⟩⟩, ⟨.polynomial 56, [11, 81, 7], ⟨259, true, (518973/1000000)⟩⟩, ⟨.polynomial 76, [14, 33, 6], ⟨148, true, (518157/1000000)⟩⟩, ⟨.polynomial 58, [18, 36, 69], ⟨589, true, (425351/1000000)⟩⟩]
def state45 : List Endpoint := [⟨589, true, (425351/1000000)⟩, ⟨148, true, (518157/1000000)⟩, ⟨259, true, (518973/1000000)⟩, ⟨239, true, (32417/62500)⟩, ⟨123, true, (439719/1000000)⟩, ⟨234, true, (5419/12500)⟩, ⟨59, true, (4299/10000)⟩, ⟨15, true, (451723/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [7], ⟨13, true, (451723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [69, 18, 39, 92, 98, 89, 88], ⟨246, true, (67317/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [68, 12, 15, 93, 38, 14, 30], ⟨267, true, (44397/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [68, 26, 89, 37, 17, 30, 53], ⟨567, true, (189931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [67, 81, 50, 26, 32, 24, 52], ⟨679, true, (176277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 26, 89, 27, 100, 4, 95], ⟨16, true, (27461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 24, 52, 4, 95, 86, 31], ⟨368, true, (115447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [66, 42, 16, 93, 9, 80, 7], ⟨579, true, (45793/200000)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (45793/200000)⟩, ⟨368, true, (115447/1000000)⟩, ⟨16, true, (27461/200000)⟩, ⟨679, true, (176277/1000000)⟩, ⟨567, true, (189931/1000000)⟩, ⟨267, true, (44397/250000)⟩, ⟨246, true, (67317/250000)⟩, ⟨13, true, (451723/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨579, true, (45793/200000)⟩, ⟨368, true, (115447/1000000)⟩, ⟨16, true, (27461/200000)⟩, ⟨679, true, (176277/1000000)⟩, ⟨567, true, (189931/1000000)⟩, ⟨267, true, (44397/250000)⟩, ⟨246, true, (67317/250000)⟩, ⟨13, true, (451723/1000000)⟩, ⟨148, true, (518157/1000000)⟩, ⟨259, true, (518973/1000000)⟩, ⟨239, true, (32417/62500)⟩, ⟨123, true, (439719/1000000)⟩, ⟨234, true, (5419/12500)⟩, ⟨59, true, (4299/10000)⟩, ⟨278, true, (341/1600)⟩, ⟨469, true, (268673/1000000)⟩, ⟨479, true, (26527/125000)⟩, ⟨147, true, (1563/6250)⟩, ⟨146, true, (230347/1000000)⟩, ⟨578, true, (103463/1000000)⟩, ⟨379, true, (86173/500000)⟩, ⟨369, true, (47703/250000)⟩, ⟨347, true, (22697/200000)⟩, ⟨138, true, (16607/100000)⟩, ⟨356, true, (228453/500000)⟩, ⟨137, true, (124489/500000)⟩, ⟨126, true, (111859/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 19, 23, 24, 26, 27, 28, 29, 31, 33, 35, 41, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [36, 17, 25, 22, 74, 73, 71], ⟨27, true, (15407/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 17, 21, 23, 56, 19, 50], ⟨167, true, (12257/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [36, 52, 27, 58, 60, 54, 10], ⟨478, true, (138111/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [36, 51, 19, 0, 15, 69, 13], ⟨237, true, (113547/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [37, 52, 20, 1, 63, 27, 34], ⟨137, true, (249003/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [37, 53, 5, 24, 29, 6, 26], ⟨367, true, (544/3125)⟩⟩, ⟨.polynomial 0, [2, 69, 28], ⟨234, true, (433579/1000000)⟩⟩, ⟨.polynomial 81, [70, 21, 4], ⟨248, true, (111059/250000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (111059/250000)⟩, ⟨234, true, (433579/1000000)⟩, ⟨367, true, (544/3125)⟩, ⟨137, true, (249003/1000000)⟩, ⟨237, true, (113547/500000)⟩, ⟨478, true, (138111/1000000)⟩, ⟨167, true, (12257/100000)⟩, ⟨27, true, (15407/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 61, [14, 69, 23], ⟨249, true, (630941/1000000)⟩⟩, ⟨.polynomial 62, [35, 14, 7], ⟨127, true, (412017/1000000)⟩⟩, ⟨.polynomial 3, [15, 71, 13], ⟨279, true, (89373/200000)⟩⟩, ⟨.polynomial 63, [67, 5, 15], ⟨356, true, (457011/1000000)⟩⟩, ⟨.polynomial 64, [68, 32, 12], ⟨359, true, (494311/1000000)⟩⟩, ⟨.polynomial 7, [24, 71, 79, 72, 56], ⟨138, true, (83041/500000)⟩⟩, ⟨.polynomial 78, [80, 34, 24, 68, 54], ⟨389, true, (77043/500000)⟩⟩, ⟨.polynomial 65, [75, 10, 74, 71, 49], ⟨347, true, (7093/62500)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (7093/62500)⟩, ⟨389, true, (77043/500000)⟩, ⟨138, true, (83041/500000)⟩, ⟨359, true, (494311/1000000)⟩, ⟨356, true, (457011/1000000)⟩, ⟨279, true, (89373/200000)⟩, ⟨127, true, (412017/1000000)⟩, ⟨249, true, (630941/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [37, 88, 77, 84, 26, 83, 60], ⟨236, true, (234889/1000000)⟩⟩, ⟨.polynomial 22, [72, 30, 66, 85, 47, 84, 63], ⟨369, true, (7633/40000)⟩⟩, ⟨.polynomial 69, [72, 31, 66, 86, 3, 45, 63], ⟨379, true, (172369/1000000)⟩⟩, ⟨.polynomial 82, [75, 11, 73, 84, 50, 82, 62], ⟨578, true, (103481/1000000)⟩⟩, ⟨.polynomial 70, [77, 81, 75, 29, 8, 82, 59], ⟨156, true, (110729/500000)⟩⟩, ⟨.polynomial 31, [85, 77, 11, 81, 84, 78, 63], ⟨147, true, (250103/1000000)⟩⟩, ⟨.polynomial 32, [85, 9, 11, 82, 13, 78, 64], ⟨479, true, (13267/62500)⟩⟩, ⟨.polynomial 35, [95, 78, 90, 34, 93, 80, 70], ⟨256, true, (48549/250000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (48549/250000)⟩, ⟨479, true, (13267/62500)⟩, ⟨147, true, (250103/1000000)⟩, ⟨156, true, (110729/500000)⟩, ⟨578, true, (103481/1000000)⟩, ⟨379, true, (172369/1000000)⟩, ⟨369, true, (7633/40000)⟩, ⟨236, true, (234889/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨256, true, (48549/250000)⟩, ⟨479, true, (13267/62500)⟩, ⟨147, true, (250103/1000000)⟩, ⟨156, true, (110729/500000)⟩, ⟨578, true, (103481/1000000)⟩, ⟨379, true, (172369/1000000)⟩, ⟨369, true, (7633/40000)⟩, ⟨236, true, (234889/1000000)⟩, ⟨347, true, (7093/62500)⟩, ⟨138, true, (83041/500000)⟩, ⟨279, true, (89373/200000)⟩, ⟨249, true, (630941/1000000)⟩, ⟨234, true, (433579/1000000)⟩, ⟨137, true, (249003/1000000)⟩, ⟨237, true, (113547/500000)⟩, ⟨478, true, (138111/1000000)⟩, ⟨27, true, (15407/125000)⟩, ⟨579, true, (45793/200000)⟩, ⟨16, true, (27461/200000)⟩, ⟨246, true, (67317/250000)⟩, ⟨13, true, (451723/1000000)⟩, ⟨259, true, (518973/1000000)⟩, ⟨239, true, (32417/62500)⟩, ⟨123, true, (439719/1000000)⟩, ⟨146, true, (230347/1000000)⟩, ⟨126, true, (111859/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨139, true, (46353/250000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 17, 19, 20, 21, 23, 24, 26, 30, 31, 33, 34, 35, 42, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [63, 28, 54, 20, 62, 48, 36], ⟨69, true, (841/8000)⟩⟩, ⟨.polynomial 72, [59, 14, 47, 24, 57, 51, 33], ⟨257, true, (35669/200000)⟩⟩, ⟨.polynomial 36, [21, 30, 56, 54, 13, 50, 38], ⟨469, true, (134337/500000)⟩⟩, ⟨.polynomial 37, [3, 31, 57, 53, 24, 51, 39], ⟨569, true, (115903/500000)⟩⟩, ⟨.polynomial 79, [16, 45, 15, 51, 26, 19, 35], ⟨278, true, (213163/1000000)⟩⟩, ⟨.polynomial 73, [57, 46, 32, 52, 33, 20, 36], ⟨178, true, (6499/50000)⟩⟩, ⟨.polynomial 75, [66, 24, 9], ⟨15, true, (451763/1000000)⟩⟩, ⟨.polynomial 52, [67, 6, 3], ⟨59, true, (429931/1000000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (429931/1000000)⟩, ⟨15, true, (451763/1000000)⟩, ⟨178, true, (6499/50000)⟩, ⟨278, true, (213163/1000000)⟩, ⟨569, true, (115903/500000)⟩, ⟨469, true, (134337/500000)⟩, ⟨257, true, (35669/200000)⟩, ⟨69, true, (841/8000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [22, 64, 16], ⟨234, true, (216791/500000)⟩⟩, ⟨.polynomial 54, [16, 63, 15], ⟨239, true, (259357/500000)⟩⟩, ⟨.polynomial 56, [10, 64, 6], ⟨259, true, (259501/500000)⟩⟩, ⟨.polynomial 76, [13, 26, 5], ⟨148, true, (259097/500000)⟩⟩, ⟨.polynomial 58, [16, 29, 53], ⟨589, true, (212723/500000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (451763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [53, 17, 32, 74, 79, 72, 71], ⟨246, true, (269269/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [53, 11, 14, 75, 31, 13, 25], ⟨267, true, (17763/100000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (17763/100000)⟩, ⟨246, true, (269269/1000000)⟩, ⟨13, true, (451763/1000000)⟩, ⟨589, true, (212723/500000)⟩, ⟨148, true, (259097/500000)⟩, ⟨259, true, (259501/500000)⟩, ⟨239, true, (259357/500000)⟩, ⟨234, true, (216791/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 64, 41, 23, 26, 21, 42], ⟨679, true, (176313/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [51, 32, 12, 73, 6, 61, 4], ⟨579, true, (228991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [51, 15, 72, 3, 75, 73], ⟨126, true, (5593/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [50, 20, 24, 27, 67, 43, 61], ⟨167, true, (61287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 63, 33, 69, 71, 65, 8], ⟨478, true, (27623/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [50, 62, 22, 0, 12, 80, 11], ⟨237, true, (113557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [51, 63, 23, 1, 74, 31, 50], ⟨137, true, (249011/1000000)⟩⟩, ⟨.polynomial 1, [30, 4, 71], ⟨123, true, (439749/1000000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (439749/1000000)⟩, ⟨137, true, (249011/1000000)⟩, ⟨237, true, (113557/500000)⟩, ⟨478, true, (27623/200000)⟩, ⟨167, true, (61287/500000)⟩, ⟨126, true, (5593/50000)⟩, ⟨579, true, (228991/1000000)⟩, ⟨679, true, (176313/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨123, true, (439749/1000000)⟩, ⟨137, true, (249011/1000000)⟩, ⟨237, true, (113557/500000)⟩, ⟨478, true, (27623/200000)⟩, ⟨167, true, (61287/500000)⟩, ⟨126, true, (5593/50000)⟩, ⟨579, true, (228991/1000000)⟩, ⟨679, true, (176313/1000000)⟩, ⟨267, true, (17763/100000)⟩, ⟨246, true, (269269/1000000)⟩, ⟨13, true, (451763/1000000)⟩, ⟨259, true, (259501/500000)⟩, ⟨239, true, (259357/500000)⟩, ⟨59, true, (429931/1000000)⟩, ⟨469, true, (134337/500000)⟩, ⟨379, true, (172369/1000000)⟩, ⟨369, true, (7633/40000)⟩, ⟨149, true, (6533/62500)⟩, ⟨139, true, (46353/250000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 21, 29, 30, 51, 52, 53, 54, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 61, [9, 39, 14], ⟨249, true, (630943/1000000)⟩⟩, ⟨.polynomial 62, [6, 9, 5], ⟨127, true, (12877/31250)⟩⟩, ⟨.polynomial 3, [10, 41, 9], ⟨279, true, (446943/1000000)⟩⟩, ⟨.polynomial 64, [37, 18, 9], ⟨359, true, (12359/25000)⟩⟩, ⟨.polynomial 65, [42, 5, 41, 38, 24], ⟨347, true, (11349/100000)⟩⟩, ⟨.polynomial 20, [21, 52, 44, 49, 17, 48, 30], ⟨236, true, (234899/1000000)⟩⟩, ⟨.polynomial 22, [39, 19, 35, 50, 24, 49, 32], ⟨369, true, (19083/100000)⟩⟩, ⟨.polynomial 31, [48, 41, 5, 45, 47, 42, 31], ⟨147, true, (25011/100000)⟩⟩]
def state53 : List Endpoint := [⟨147, true, (25011/100000)⟩, ⟨369, true, (19083/100000)⟩, ⟨236, true, (234899/1000000)⟩, ⟨347, true, (11349/100000)⟩, ⟨359, true, (12359/25000)⟩, ⟨279, true, (446943/1000000)⟩, ⟨127, true, (12877/31250)⟩, ⟨249, true, (630943/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 32, [48, 4, 5, 46, 7, 42, 32], ⟨479, true, (212291/1000000)⟩⟩, ⟨.polynomial 35, [56, 42, 52, 9, 55, 44, 36], ⟨256, true, (971/5000)⟩⟩, ⟨.polynomial 71, [56, 28, 49, 20, 55, 43, 33], ⟨69, true, (105131/1000000)⟩⟩, ⟨.polynomial 37, [1, 29, 50, 46, 22, 44, 34], ⟨569, true, (231811/1000000)⟩⟩, ⟨.polynomial 73, [49, 40, 29, 44, 30, 15, 33], ⟨178, true, (129981/1000000)⟩⟩, ⟨.polynomial 52, [56, 2, 1], ⟨59, true, (214971/500000)⟩⟩, ⟨.polynomial 53, [16, 54, 9], ⟨234, true, (108401/250000)⟩⟩, ⟨.polynomial 83, [9, 20, 48], ⟨123, true, (439759/1000000)⟩⟩]
def state54 : List Endpoint := [⟨123, true, (439759/1000000)⟩, ⟨234, true, (108401/250000)⟩, ⟨59, true, (214971/500000)⟩, ⟨178, true, (129981/1000000)⟩, ⟨569, true, (231811/1000000)⟩, ⟨69, true, (105131/1000000)⟩, ⟨256, true, (971/5000)⟩, ⟨479, true, (212291/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 54, [10, 55, 9], ⟨239, true, (518729/1000000)⟩⟩, ⟨.polynomial 56, [7, 56, 5], ⟨259, true, (519011/1000000)⟩⟩, ⟨.polynomial 76, [10, 21, 5], ⟨148, true, (259103/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 49, 20, 53, 55, 50, 0], ⟨478, true, (34529/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [39, 48, 11, 0, 5, 62, 3], ⟨237, true, (2839/12500)⟩⟩, ⟨.polynomial 0, [0, 61, 16], ⟨234, true, (43361/100000)⟩⟩, ⟨.polynomial 20, [15, 69, 61, 66, 5, 65, 47], ⟨236, true, (234903/1000000)⟩⟩, ⟨.polynomial 22, [56, 9, 52, 67, 41, 66, 49], ⟨369, true, (190831/1000000)⟩⟩]
def state55 : List Endpoint := [⟨369, true, (190831/1000000)⟩, ⟨236, true, (234903/1000000)⟩, ⟨234, true, (43361/100000)⟩, ⟨237, true, (2839/12500)⟩, ⟨478, true, (34529/250000)⟩, ⟨148, true, (259103/500000)⟩, ⟨259, true, (519011/1000000)⟩, ⟨239, true, (518729/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨369, true, (190831/1000000)⟩, ⟨236, true, (234903/1000000)⟩, ⟨234, true, (43361/100000)⟩, ⟨478, true, (34529/250000)⟩, ⟨259, true, (519011/1000000)⟩, ⟨239, true, (518729/1000000)⟩, ⟨123, true, (439759/1000000)⟩, ⟨249, true, (630943/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 4, 6, 7, 8, 23, 42, 45, 46, 47, 51, 52, 56, 57, 59, 63, 64, 67, 70, 71] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 35, [21, 15, 19, 6, 20, 16, 12], ⟨256, true, (194201/1000000)⟩⟩, ⟨.polynomial 37, [0, 9, 18, 17, 5, 16, 12], ⟨569, true, (231813/1000000)⟩⟩, ⟨.polynomial 79, [4, 15, 9, 16, 7, 5, 11], ⟨278, true, (10659/50000)⟩⟩, ⟨.polynomial 56, [2, 20, 1], ⟨259, true, (259507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [14, 4, 21, 5, 1, 18, 17], ⟨678, true, (123457/1000000)⟩⟩]
def state56 : List Endpoint := [⟨678, true, (123457/1000000)⟩, ⟨259, true, (259507/500000)⟩, ⟨278, true, (10659/50000)⟩, ⟨569, true, (231813/1000000)⟩, ⟨256, true, (194201/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-259507/500000),[])]
def factor1 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-123457/1000000),[])]
def factor2 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2]
theorem coordinateFactors_hold (_p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨259, true, (259507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((259507/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (123457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((123457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(266629/1000000)), ((31/251),(71553/200000)), ((369457/500000),(220/251)), ((74187017/100400000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((586353/1000000),(156699/200000)), ((356743/1000000),(110777/200000)), ((881807/1000000),1), ((31/251),(120948109/502000000)), ((31/251),(357481/1000000)), ((881807/1000000),1)]

def cutGroup0 : List Cut := [⟨0,12,false,(357481/1000000)⟩, ⟨1,9,true,(356743/1000000)⟩, ⟨2,8,true,(586353/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state56, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  exact coordinate_bounds p hbox hs hstate56


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) true, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (2,4,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (2,4,7) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) false hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-222925210233/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) true) := by
    apply Bracket.fact_intro (0,4,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
            [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((183510925491/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-107661037/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-129011451849/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((-1851720539661/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((589631383069/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-296537032827/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-5971772220433/25100000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-21178407894421/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-25208976691/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-414639/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-6216341137533/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1323225177219/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-7521060138763/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-189999823801239/502000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1238520876889/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((9136793956697/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-6074571034077129/63001000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (42499659733/63001000000)⟩, ⟨158, false, (25215755083/31500500000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (130457507/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨236, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (21605027/50200000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145211971493187/251000000000000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨148, true, (249986945624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (381433/1000000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (57998441938697/125500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (1195764618261/12550000000000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨128, true, (27070857391847/62750000000000)⟩, ⟨127, true, (296537032827/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨249, true, (28440165952393/50200000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (135972237707/1000000000000)⟩, ⟨236, true, (34007257227/200000000000)⟩, ⟨235, true, (381149/1000000)⟩, ⟨89, true, (17187993913232323/31500500000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (99687873188799/251000000000000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨37, true, (222925210233/1000000000000)⟩, ⟨36, true, (190351229849/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨34, true, (29027645939769/50200000000000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨27, true, (797153747/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (42499659733/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((42499659733/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (25215755083/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((25215755083/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (42499659733/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((42499659733/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,7) true (130457507/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 7 true
              [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8])] ((130457507/251000000))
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
    cap_seed hs (3,4,9) true (25215755083/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25215755083/31500500000))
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
    cap_seed hs (2,7,9) true (33131449/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((33131449/50200000))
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
    cap_seed hs (2,5,1) true (10236753893/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10236753893/12600200000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,4,5) true (5314261665817981/12600200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((5314261665817981/12600200000000000))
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
    cap_seed hs (2,3,7) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,6) true (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 true
              [(1,[2, 7]), (-1,[1, 7])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (21605027/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((21605027/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,6) true (1051548539/2520040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((1051548539/2520040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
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
    cap_seed hs (0,3,4) true (50474640249/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50474640249/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (145211971493187/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-145211971493187/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (36226134733/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-36226134733/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,8) true (249986945624399/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-249986945624399/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (381433/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-381433/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,6) true (414639/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
              [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-414639/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,1) true (369457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-369457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (42454858383219/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-42454858383219/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (185467508950449/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-185467508950449/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (57998441938697/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-57998441938697/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,7) false (1195764618261/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 7 true
              [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7])] ((-1195764618261/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,9) false (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (27070857391847/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-27070857391847/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (296537032827/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-296537032827/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (36284533687099/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-36284533687099/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (28440165952393/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-28440165952393/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,6) true (8467503/39375625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
              [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-8467503/39375625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (18620929959/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-18620929959/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (2363446107/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-2363446107/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (135972237707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-135972237707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (34007257227/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-34007257227/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (381149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-381149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (17187993913232323/31500500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-17187993913232323/31500500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (4090082557/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-4090082557/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (4177136941281/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-4177136941281/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (99687873188799/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-99687873188799/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,1) true (94457/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-94457/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (12526359751/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-12526359751/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (30590242952423/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-30590242952423/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (222925210233/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-222925210233/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (190351229849/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-190351229849/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (369457/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-369457/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (29027645939769/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-29027645939769/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (27336017/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-27336017/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (797153747/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-797153747/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (6284744917/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-6284744917/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (5027797527/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5027797527/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (-1,[34, 247]), (1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,5,1,7,9⟩
def clause : Clause := [[(-1,[158, 789]), (-1,[578, 189]), (1,[589, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 2 3 4 7
def clause : Clause := [[(1,[234, 57]), (-1,[347, 25]), (-1,[247, 35]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 1 6 7
def clause : Clause := [[(-1,[126, 57]), (-1,[167, 25]), (1,[267, 15]), (-1,[127, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 3 5 7
def clause : Clause := [[(-1,[35, 247]), (-1,[357, 24]), (1,[57, 234]), (-1,[37, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 4 1 7 8 9
def clause : Clause := [[(1,[178, 349]), (-1,[789, 134]), (-1,[189, 347]), (-1,[179, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (-1,[178, 345]), (1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (-1,[478, 136]), (1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 8 3 5 1 7
def clause : Clause := [[(1,[135, 478]), (-1,[157, 348]), (-1,[137, 458]), (-1,[357, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (1,[679, 135]), (-1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (-1,[457, 128]), (1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 8 3 4 5 7
def clause : Clause := [[(-1,[345, 178]), (-1,[457, 138]), (-1,[357, 148]), (1,[347, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 8 9 3 5 1 7
def clause : Clause := [[(-1,[135, 789]), (-1,[157, 389]), (1,[137, 589]), (-1,[357, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (-1,[247]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (2,3,8,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(-1,[345, 137]), (-1,[134, 357]), (1,[347, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 8 3 4 1 9
def clause : Clause := [[(-1,[134, 789]), (-1,[149, 378]), (-1,[139, 478]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 7 8 2 3 4 9
def clause : Clause := [[(-1,[234, 789]), (1,[349, 278]), (-1,[249, 378]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 4 3 5 7 8
def clause : Clause := [[(-1,[357, 248]), (1,[578, 234]), (-1,[378, 245]), (-1,[358, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,7,9) true (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    signed_clause hs C77.terms (by simpa [C77.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 68, 55], ⟨234, true, (80493/250000)⟩⟩, ⟨.polynomial 1, [75, 66, 50], ⟨123, true, (89009/250000)⟩⟩, ⟨.polynomial 2, [76, 62, 49], ⟨239, true, (89009/250000)⟩⟩, ⟨.polynomial 3, [64, 63, 37], ⟨279, true, (879/3125)⟩⟩, ⟨.polynomial 4, [94, 85, 92, 88, 35], ⟨46, true, (52267/500000)⟩⟩, ⟨.polynomial 5, [75, 65, 74, 67, 18], ⟨126, true, (52561/500000)⟩⟩, ⟨.polynomial 6, [95, 60, 92, 64, 38], ⟨358, true, (51281/500000)⟩⟩, ⟨.polynomial 7, [5, 61, 79, 64, 29], ⟨138, true, (15429/100000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (15429/100000)⟩, ⟨358, true, (51281/500000)⟩, ⟨126, true, (52561/500000)⟩, ⟨46, true, (52267/500000)⟩, ⟨279, true, (879/3125)⟩, ⟨239, true, (89009/250000)⟩, ⟨123, true, (89009/250000)⟩, ⟨234, true, (80493/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [105, 63, 98, 76, 30], ⟨47, true, (54797/500000)⟩⟩, ⟨.polynomial 9, [60, 48, 2, 49, 16], ⟨578, true, (1489/15625)⟩⟩, ⟨.polynomial 10, [76, 59, 4, 63, 30], ⟨156, true, (199173/1000000)⟩⟩, ⟨.polynomial 11, [81, 49, 73, 56, 23], ⟨149, true, (101141/1000000)⟩⟩, ⟨.polynomial 12, [61, 51, 4, 1, 19], ⟨168, true, (19289/200000)⟩⟩, ⟨.polynomial 13, [66, 49, 62, 51, 15], ⟨139, true, (46353/250000)⟩⟩, ⟨.polynomial 14, [53, 50, 52, 1, 16], ⟨189, true, (30087/200000)⟩⟩, ⟨.polynomial 15, [101, 48, 91, 61, 38], ⟨389, true, (442/3125)⟩⟩]
def state1 : List Endpoint := [⟨389, true, (442/3125)⟩, ⟨189, true, (30087/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨168, true, (19289/200000)⟩, ⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨578, true, (1489/15625)⟩, ⟨47, true, (54797/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 49, 6, 1, 16], ⟨178, true, (101009/1000000)⟩⟩, ⟨.polynomial 17, [66, 99, 53, 107, 3, 12, 45], ⟨369, true, (146209/1000000)⟩⟩, ⟨.polynomial 18, [64, 100, 51, 108, 2, 9, 45], ⟨379, true, (28211/200000)⟩⟩, ⟨.polynomial 19, [74, 115, 87, 108, 92, 103, 41], ⟨57, true, (173197/1000000)⟩⟩, ⟨.polynomial 20, [2, 116, 80, 109, 17, 101, 44], ⟨236, true, (198489/1000000)⟩⟩, ⟨.polynomial 20, [3, 117, 81, 110, 18, 102, 40], ⟨59, true, (157049/500000)⟩⟩, ⟨.polynomial 21, [16, 2, 59, 118, 86, 103, 48], ⟨267, true, (19497/200000)⟩⟩, ⟨.polynomial 22, [72, 1, 59, 112, 9, 104, 49], ⟨369, true, (174507/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (174507/1000000)⟩, ⟨267, true, (19497/200000)⟩, ⟨59, true, (157049/500000)⟩, ⟨236, true, (198489/1000000)⟩, ⟨57, true, (173197/1000000)⟩, ⟨379, true, (28211/200000)⟩, ⟨369, true, (146209/1000000)⟩, ⟨178, true, (101009/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [113, 92, 75, 121, 111, 95, 46], ⟨57, true, (195591/1000000)⟩⟩, ⟨.polynomial 24, [76, 92, 6, 96, 75, 93, 47], ⟨579, true, (43417/250000)⟩⟩, ⟨.polynomial 25, [9, 25, 72, 96, 18, 94, 40], ⟨137, true, (175139/1000000)⟩⟩, ⟨.polynomial 26, [116, 87, 79, 118, 108, 24, 38], ⟨36, true, (97603/500000)⟩⟩, ⟨.polynomial 26, [117, 88, 80, 119, 109, 25, 57], ⟨259, true, (352257/1000000)⟩⟩, ⟨.polynomial 27, [86, 89, 78, 96, 85, 91, 46], ⟨146, true, (222393/1000000)⟩⟩, ⟨.polynomial 28, [63, 87, 15, 85, 65, 84, 38], ⟨178, true, (7133/62500)⟩⟩, ⟨.polynomial 29, [128, 82, 99, 120, 124, 89, 52], ⟨47, true, (66253/500000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (66253/500000)⟩, ⟨178, true, (7133/62500)⟩, ⟨146, true, (222393/1000000)⟩, ⟨259, true, (352257/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨137, true, (175139/1000000)⟩, ⟨579, true, (43417/250000)⟩, ⟨57, true, (195591/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [65, 121, 108, 83, 109, 25, 38], ⟨78, true, (98327/500000)⟩⟩, ⟨.polynomial 31, [103, 84, 97, 91, 101, 86, 54], ⟨147, true, (231161/1000000)⟩⟩, ⟨.polynomial 32, [102, 84, 30, 92, 101, 85, 55], ⟨479, true, (163217/1000000)⟩⟩, ⟨.polynomial 33, [1, 28, 4, 93, 76, 86, 42], ⟨478, true, (2999/31250)⟩⟩, ⟨.polynomial 34, [69, 89, 21, 87, 71, 29, 42], ⟨178, true, (30627/250000)⟩⟩, ⟨.polynomial 35, [133, 86, 118, 35, 131, 90, 67], ⟨256, true, (45601/250000)⟩⟩, ⟨.polynomial 36, [107, 24, 98, 95, 105, 87, 58], ⟨469, true, (48873/200000)⟩⟩, ⟨.polynomial 37, [1, 25, 99, 92, 10, 88, 59], ⟨569, true, (205001/1000000)⟩⟩]
def state4 : List Endpoint := [⟨569, true, (205001/1000000)⟩, ⟨469, true, (48873/200000)⟩, ⟨256, true, (45601/250000)⟩, ⟨178, true, (30627/250000)⟩, ⟨478, true, (2999/31250)⟩, ⟨479, true, (163217/1000000)⟩, ⟨147, true, (231161/1000000)⟩, ⟨78, true, (98327/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨569, true, (205001/1000000)⟩, ⟨469, true, (48873/200000)⟩, ⟨256, true, (45601/250000)⟩, ⟨178, true, (30627/250000)⟩, ⟨478, true, (2999/31250)⟩, ⟨479, true, (163217/1000000)⟩, ⟨147, true, (231161/1000000)⟩, ⟨78, true, (98327/500000)⟩, ⟨47, true, (66253/500000)⟩, ⟨146, true, (222393/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨137, true, (175139/1000000)⟩, ⟨579, true, (43417/250000)⟩, ⟨57, true, (195591/1000000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨267, true, (19497/200000)⟩, ⟨236, true, (198489/1000000)⟩, ⟨389, true, (442/3125)⟩, ⟨189, true, (30087/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨138, true, (15429/100000)⟩, ⟨358, true, (51281/500000)⟩, ⟨126, true, (52561/500000)⟩, ⟨123, true, (89009/250000)⟩, ⟨234, true, (80493/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨158, false, (25215755083/31500500000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨147, false, (130457507/251000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨279, false, (33131449/50200000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (145211971493187/251000000000000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨148, true, (249986945624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (57998441938697/125500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨128, true, (27070857391847/62750000000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (381149/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨37, true, (222925210233/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨27, true, (797153747/7875125000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 24, 25, 26, 28, 29, 32, 33, 34, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 70, 71, 73, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 102, 103, 106, 108, 110, 111, 112, 115, 118, 119, 120, 121, 123, 124, 125, 126, 127, 129, 131, 132, 133, 134, 135, 136, 137, 138] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [6, 63, 3, 69, 4, 64, 30], ⟨367, true, (273/2500)⟩⟩, ⟨.polynomial 39, [63, 21, 53, 71, 18, 7, 31], ⟨379, true, (73587/500000)⟩⟩, ⟨.polynomial 40, [58, 70, 13, 61, 67, 59, 35], ⟨478, true, (102171/1000000)⟩⟩, ⟨.polynomial 41, [2, 57, 1, 24, 17, 59, 36], ⟨679, true, (10273/100000)⟩⟩, ⟨.polynomial 42, [66, 58, 56, 71, 21, 60, 32], ⟨379, true, (73929/500000)⟩⟩, ⟨.polynomial 43, [62, 70, 27, 65, 73, 61, 40], ⟨578, true, (99959/1000000)⟩⟩, ⟨.polynomial 44, [85, 9, 66, 81, 83, 61, 36], ⟨257, true, (155253/1000000)⟩⟩, ⟨.polynomial 45, [78, 10, 67, 29, 72, 64, 35], ⟨347, true, (47341/500000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (47341/500000)⟩, ⟨257, true, (155253/1000000)⟩, ⟨578, true, (99959/1000000)⟩, ⟨379, true, (73929/500000)⟩, ⟨679, true, (10273/100000)⟩, ⟨478, true, (102171/1000000)⟩, ⟨379, true, (73587/500000)⟩, ⟨367, true, (273/2500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [106, 61, 94, 81, 104, 9, 48], ⟨69, true, (97209/1000000)⟩⟩, ⟨.polynomial 47, [35, 12, 87, 71, 34, 6, 44], ⟨278, true, (82453/500000)⟩⟩, ⟨.polynomial 48, [77, 62, 64, 72, 29, 4, 42], ⟨178, true, (127361/1000000)⟩⟩, ⟨.polynomial 49, [92, 63, 76, 83, 4, 28, 38], ⟨237, true, (148809/1000000)⟩⟩, ⟨.polynomial 50, [79, 64, 68, 29, 77, 30, 39], ⟨137, true, (183371/1000000)⟩⟩, ⟨.polynomial 51, [21, 20, 10], ⟨48, true, (431331/1000000)⟩⟩, ⟨.polynomial 52, [99, 5, 14], ⟨59, true, (39521/100000)⟩⟩, ⟨.polynomial 53, [3, 92, 7], ⟨234, true, (336491/1000000)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (336491/1000000)⟩, ⟨59, true, (39521/100000)⟩, ⟨48, true, (431331/1000000)⟩, ⟨137, true, (183371/1000000)⟩, ⟨237, true, (148809/1000000)⟩, ⟨178, true, (127361/1000000)⟩, ⟨278, true, (82453/500000)⟩, ⟨69, true, (97209/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [32, 89, 30], ⟨239, true, (116499/250000)⟩⟩, ⟨.polynomial 55, [95, 94, 48], ⟨127, true, (312163/1000000)⟩⟩, ⟨.polynomial 56, [20, 91, 18], ⟨259, true, (96081/200000)⟩⟩, ⟨.polynomial 57, [34, 92, 15], ⟨279, true, (58643/200000)⟩⟩, ⟨.polynomial 58, [14, 32, 72], ⟨589, true, (366627/1000000)⟩⟩, ⟨.polynomial 59, [4, 57], ⟨237, true, (82679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 87, 35, 112, 8, 90, 81], ⟨478, true, (64449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [73, 87, 106, 33, 110, 94, 84], ⟨456, true, (134119/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (134119/1000000)⟩, ⟨478, true, (64449/500000)⟩, ⟨237, true, (82679/500000)⟩, ⟨589, true, (366627/1000000)⟩, ⟨279, true, (58643/200000)⟩, ⟨259, true, (96081/200000)⟩, ⟨127, true, (312163/1000000)⟩, ⟨239, true, (116499/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [73, 45, 107, 109, 122, 103, 102], ⟨246, true, (53773/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [74, 46, 108, 110, 119, 18, 7], ⟨267, true, (69659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [72, 18, 103, 4, 123, 117, 113], ⟨57, true, (27503/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [73, 19, 104, 5, 29, 93, 3], ⟨567, true, (90287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 1,9, true⟩, [74, 20, 105, 6, 102, 47, 48], ⟨179, true, (11413/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [73, 93, 53, 45, 9, 24, 0], ⟨679, true, (144737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 39, 54, 5, 110, 98, 52], ⟨368, true, (559/5000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [70, 8, 21, 108, 12, 89, 10], ⟨579, true, (103609/500000)⟩⟩]
def state8 : List Endpoint := [⟨579, true, (103609/500000)⟩, ⟨368, true, (559/5000)⟩, ⟨679, true, (144737/1000000)⟩, ⟨179, true, (11413/100000)⟩, ⟨567, true, (90287/500000)⟩, ⟨57, true, (27503/100000)⟩, ⟨267, true, (69659/500000)⟩, ⟨246, true, (53773/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨579, true, (103609/500000)⟩, ⟨368, true, (559/5000)⟩, ⟨679, true, (144737/1000000)⟩, ⟨567, true, (90287/500000)⟩, ⟨57, true, (27503/100000)⟩, ⟨267, true, (69659/500000)⟩, ⟨246, true, (53773/200000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨259, true, (96081/200000)⟩, ⟨239, true, (116499/250000)⟩, ⟨234, true, (336491/1000000)⟩, ⟨59, true, (39521/100000)⟩, ⟨137, true, (183371/1000000)⟩, ⟨178, true, (127361/1000000)⟩, ⟨347, true, (47341/500000)⟩, ⟨578, true, (99959/1000000)⟩, ⟨379, true, (73929/500000)⟩, ⟨469, true, (48873/200000)⟩, ⟨479, true, (163217/1000000)⟩, ⟨146, true, (222393/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨236, true, (198489/1000000)⟩, ⟨389, true, (442/3125)⟩, ⟨139, true, (46353/250000)⟩, ⟨138, true, (15429/100000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨148, true, (249986945624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 13, 15, 16, 17, 19, 21, 24, 26, 27, 33, 37, 41, 42, 46, 48, 49, 51, 54, 55, 59, 61, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [33, 17, 64, 6, 82, 74, 71], ⟨16, true, (133243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [34, 18, 65, 7, 69, 66], ⟨126, true, (111809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [32, 20, 18, 16, 59, 21, 50], ⟨167, true, (1169/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, false⟩, [32, 53, 15, 61, 66, 65], ⟨347, true, (1303/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [33, 54, 16, 62, 64, 57, 55], ⟨478, true, (13597/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,2, false⟩, [33, 52, 23, 0, 89, 85, 84], ⟨27, true, (121399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [34, 53, 24, 1, 16, 76, 15], ⟨237, true, (201749/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [35, 54, 25, 2, 69, 32, 31], ⟨137, true, (6029/25000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (6029/25000)⟩, ⟨237, true, (201749/1000000)⟩, ⟨27, true, (121399/1000000)⟩, ⟨478, true, (13597/100000)⟩, ⟨347, true, (1303/12500)⟩, ⟨167, true, (1169/10000)⟩, ⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [36, 55, 26, 3, 69, 9, 29], ⟨367, true, (83661/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [36, 56, 9, 24, 87, 86, 85], ⟨37, true, (12593/50000)⟩⟩, ⟨.polynomial 60, [30, 9, 67], ⟨13, true, (421449/1000000)⟩⟩, ⟨.polynomial 0, [4, 78, 7], ⟨234, true, (398989/1000000)⟩⟩, ⟨.polynomial 1, [34, 10, 69], ⟨123, true, (201649/500000)⟩⟩, ⟨.polynomial 61, [19, 77, 30], ⟨249, true, (60623/100000)⟩⟩, ⟨.polynomial 62, [12, 19, 11], ⟨127, true, (368027/1000000)⟩⟩, ⟨.polynomial 3, [20, 79, 17], ⟨279, true, (75411/200000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (75411/200000)⟩, ⟨127, true, (368027/1000000)⟩, ⟨249, true, (60623/100000)⟩, ⟨123, true, (201649/500000)⟩, ⟨234, true, (398989/1000000)⟩, ⟨13, true, (421449/1000000)⟩, ⟨37, true, (12593/50000)⟩, ⟨367, true, (83661/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [74, 7, 19], ⟨356, true, (6889/15625)⟩⟩, ⟨.polynomial 64, [75, 33, 17], ⟨359, true, (112019/250000)⟩⟩, ⟨.polynomial 7, [5, 78, 88, 80, 59], ⟨138, true, (3219/20000)⟩⟩, ⟨.polynomial 65, [82, 11, 81, 77, 48], ⟨347, true, (112383/1000000)⟩⟩, ⟨.polynomial 66, [24, 46, 92, 78, 66], ⟨578, true, (102813/1000000)⟩⟩, ⟨.polynomial 67, [89, 78, 19, 83, 60], ⟨146, true, (229301/1000000)⟩⟩, ⟨.polynomial 68, [84, 71, 46, 77, 51], ⟨149, true, (6533/62500)⟩⟩, ⟨.polynomial 20, [44, 106, 87, 101, 32, 96, 65], ⟨236, true, (111269/500000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (111269/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨146, true, (229301/1000000)⟩, ⟨578, true, (102813/1000000)⟩, ⟨347, true, (112383/1000000)⟩, ⟨138, true, (3219/20000)⟩, ⟨359, true, (112019/250000)⟩, ⟨356, true, (6889/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [81, 35, 72, 102, 48, 97, 68], ⟨369, true, (185937/1000000)⟩⟩, ⟨.polynomial 69, [81, 36, 72, 103, 48, 29, 68], ⟨379, true, (164717/1000000)⟩⟩, ⟨.polynomial 26, [104, 90, 9, 105, 99, 35, 58], ⟨36, true, (26573/125000)⟩⟩, ⟨.polynomial 70, [86, 91, 84, 35, 10, 92, 64], ⟨156, true, (53591/250000)⟩⟩, ⟨.polynomial 31, [96, 86, 13, 91, 95, 87, 68], ⟨147, true, (242887/1000000)⟩⟩, ⟨.polynomial 32, [96, 11, 13, 92, 15, 87, 69], ⟨479, true, (9603/50000)⟩⟩, ⟨.polynomial 35, [113, 87, 103, 17, 111, 89, 75], ⟨256, true, (23633/125000)⟩⟩, ⟨.polynomial 71, [112, 55, 95, 20, 110, 88, 70], ⟨69, true, (5043/50000)⟩⟩]
def state12 : List Endpoint := [⟨69, true, (5043/50000)⟩, ⟨256, true, (23633/125000)⟩, ⟨479, true, (9603/50000)⟩, ⟨147, true, (242887/1000000)⟩, ⟨156, true, (53591/250000)⟩, ⟨36, true, (26573/125000)⟩, ⟨379, true, (164717/1000000)⟩, ⟨369, true, (185937/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [101, 24, 86, 19, 99, 91, 63], ⟨257, true, (86401/500000)⟩⟩, ⟨.polynomial 36, [39, 57, 97, 95, 19, 90, 72], ⟨469, true, (132539/500000)⟩⟩, ⟨.polynomial 37, [3, 58, 98, 93, 42, 91, 73], ⟨569, true, (224929/1000000)⟩⟩, ⟨.polynomial 47, [23, 48, 103, 91, 22, 30, 66], ⟨278, true, (198941/1000000)⟩⟩, ⟨.polynomial 73, [98, 83, 13, 92, 60, 31, 66], ⟨178, true, (32371/250000)⟩⟩, ⟨.polynomial 74, [10, 5, 12], ⟨39, true, (499381/1000000)⟩⟩, ⟨.polynomial 75, [111, 37, 10], ⟨15, true, (440607/1000000)⟩⟩, ⟨.polynomial 52, [112, 7, 4], ⟨59, true, (418789/1000000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (418789/1000000)⟩, ⟨15, true, (440607/1000000)⟩, ⟨39, true, (499381/1000000)⟩, ⟨178, true, (32371/250000)⟩, ⟨278, true, (198941/1000000)⟩, ⟨569, true, (224929/1000000)⟩, ⟨469, true, (132539/500000)⟩, ⟨257, true, (86401/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨59, true, (418789/1000000)⟩, ⟨15, true, (440607/1000000)⟩, ⟨39, true, (499381/1000000)⟩, ⟨178, true, (32371/250000)⟩, ⟨278, true, (198941/1000000)⟩, ⟨569, true, (224929/1000000)⟩, ⟨469, true, (132539/500000)⟩, ⟨257, true, (86401/500000)⟩, ⟨256, true, (23633/125000)⟩, ⟨479, true, (9603/50000)⟩, ⟨147, true, (242887/1000000)⟩, ⟨156, true, (53591/250000)⟩, ⟨36, true, (26573/125000)⟩, ⟨379, true, (164717/1000000)⟩, ⟨369, true, (185937/1000000)⟩, ⟨236, true, (111269/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨146, true, (229301/1000000)⟩, ⟨578, true, (102813/1000000)⟩, ⟨347, true, (112383/1000000)⟩, ⟨138, true, (3219/20000)⟩, ⟨356, true, (6889/15625)⟩, ⟨279, true, (75411/200000)⟩, ⟨127, true, (368027/1000000)⟩, ⟨37, true, (12593/50000)⟩, ⟨137, true, (6029/25000)⟩, ⟨237, true, (201749/1000000)⟩, ⟨27, true, (121399/1000000)⟩, ⟨478, true, (13597/100000)⟩, ⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (103609/500000)⟩, ⟨57, true, (27503/100000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (27336017/251000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 30, 32, 33, 34, 35, 38, 39, 40, 44, 47, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 117, 118, 119, 121, 122, 123, 124, 125] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 53, [26, 74, 19], ⟨234, true, (101783/250000)⟩⟩, ⟨.polynomial 54, [16, 72, 15], ⟨239, true, (20059/40000)⟩⟩, ⟨.polynomial 56, [10, 73, 7], ⟨259, true, (506993/1000000)⟩⟩, ⟨.polynomial 76, [13, 31, 6], ⟨148, true, (508341/1000000)⟩⟩, ⟨.polynomial 58, [22, 35, 60], ⟨589, true, (403031/1000000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (440607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 71, 38, 30, 84, 40, 64], ⟨179, true, (121997/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [60, 18, 37, 87, 95, 83, 82], ⟨246, true, (13457/50000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (13457/50000)⟩, ⟨179, true, (121997/1000000)⟩, ⟨13, true, (440607/1000000)⟩, ⟨589, true, (403031/1000000)⟩, ⟨148, true, (508341/1000000)⟩, ⟨259, true, (506993/1000000)⟩, ⟨239, true, (20059/40000)⟩, ⟨234, true, (101783/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [61, 19, 38, 88, 35, 15, 31], ⟨267, true, (166529/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [59, 28, 83, 35, 96, 92, 90], ⟨57, true, (34381/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [60, 29, 84, 36, 18, 31, 43], ⟨567, true, (186703/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 75, 40, 26, 33, 24, 4], ⟨679, true, (82587/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 26, 83, 27, 98, 6, 90], ⟨16, true, (33983/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [57, 30, 42, 5, 90, 80, 33], ⟨368, true, (22773/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [57, 42, 18, 88, 11, 74, 9], ⟨579, true, (221977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 21, 86, 7, 90, 87], ⟨126, true, (27961/250000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (27961/250000)⟩, ⟨579, true, (221977/1000000)⟩, ⟨368, true, (22773/200000)⟩, ⟨16, true, (33983/250000)⟩, ⟨679, true, (82587/500000)⟩, ⟨567, true, (186703/1000000)⟩, ⟨57, true, (34381/125000)⟩, ⟨267, true, (166529/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [56, 26, 41, 35, 105, 104, 102], ⟨27, true, (61153/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [56, 26, 30, 36, 81, 34, 74], ⟨167, true, (60523/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [56, 77, 43, 83, 85, 79, 14], ⟨478, true, (137069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [56, 75, 28, 0, 18, 96, 17], ⟨237, true, (27413/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [57, 76, 29, 1, 89, 40, 54], ⟨137, true, (245599/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [58, 77, 30, 2, 89, 7, 35], ⟨367, true, (171107/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [58, 78, 7, 40, 105, 104, 24], ⟨37, true, (255273/1000000)⟩⟩, ⟨.polynomial 60, [35, 10, 87], ⟨13, true, (110379/250000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (110379/250000)⟩, ⟨37, true, (255273/1000000)⟩, ⟨367, true, (171107/1000000)⟩, ⟨137, true, (245599/1000000)⟩, ⟨237, true, (27413/125000)⟩, ⟨478, true, (137069/1000000)⟩, ⟨167, true, (60523/500000)⟩, ⟨27, true, (61153/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (110379/250000)⟩, ⟨37, true, (255273/1000000)⟩, ⟨367, true, (171107/1000000)⟩, ⟨137, true, (245599/1000000)⟩, ⟨237, true, (27413/125000)⟩, ⟨478, true, (137069/1000000)⟩, ⟨167, true, (60523/500000)⟩, ⟨27, true, (61153/500000)⟩, ⟨126, true, (27961/250000)⟩, ⟨579, true, (221977/1000000)⟩, ⟨16, true, (33983/250000)⟩, ⟨679, true, (82587/500000)⟩, ⟨567, true, (186703/1000000)⟩, ⟨57, true, (34381/125000)⟩, ⟨267, true, (166529/1000000)⟩, ⟨246, true, (13457/50000)⟩, ⟨259, true, (506993/1000000)⟩, ⟨239, true, (20059/40000)⟩, ⟨59, true, (418789/1000000)⟩, ⟨469, true, (132539/500000)⟩, ⟨379, true, (164717/1000000)⟩, ⟨369, true, (185937/1000000)⟩, ⟨236, true, (111269/500000)⟩, ⟨149, true, (6533/62500)⟩, ⟨347, true, (112383/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4177136941281/6275000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 21, 22, 24, 30, 37, 38, 39, 40, 43, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 0, [4, 66, 24], ⟨234, true, (424687/1000000)⟩⟩, ⟨.polynomial 1, [23, 9, 57], ⟨123, true, (213691/500000)⟩⟩, ⟨.polynomial 61, [17, 65, 21], ⟨249, true, (313609/500000)⟩⟩, ⟨.polynomial 62, [11, 17, 9], ⟨127, true, (399419/1000000)⟩⟩, ⟨.polynomial 3, [18, 67, 15], ⟨279, true, (424703/1000000)⟩⟩, ⟨.polynomial 63, [62, 7, 17], ⟨356, true, (45081/100000)⟩⟩, ⟨.polynomial 64, [63, 26, 15], ⟨359, true, (239847/500000)⟩⟩, ⟨.polynomial 7, [5, 66, 76, 68, 49], ⟨138, true, (20543/125000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (20543/125000)⟩, ⟨359, true, (239847/500000)⟩, ⟨356, true, (45081/100000)⟩, ⟨279, true, (424703/1000000)⟩, ⟨127, true, (399419/1000000)⟩, ⟨249, true, (313609/500000)⟩, ⟨123, true, (213691/500000)⟩, ⟨234, true, (424687/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 78, [77, 28, 25, 63, 47], ⟨389, true, (2971/20000)⟩⟩, ⟨.polynomial 65, [71, 12, 70, 66, 39], ⟨347, true, (113009/1000000)⟩⟩, ⟨.polynomial 66, [23, 37, 81, 67, 57], ⟨578, true, (3213/31250)⟩⟩, ⟨.polynomial 20, [32, 89, 74, 85, 28, 83, 54], ⟨236, true, (14437/62500)⟩⟩, ⟨.polynomial 22, [68, 30, 61, 86, 38, 84, 57], ⟨369, true, (9463/50000)⟩⟩, ⟨.polynomial 69, [68, 31, 61, 87, 4, 26, 57], ⟨379, true, (169453/1000000)⟩⟩, ⟨.polynomial 26, [88, 77, 8, 89, 86, 31, 47], ⟨36, true, (273/1250)⟩⟩, ⟨.polynomial 27, [76, 78, 71, 12, 75, 79, 53], ⟨146, true, (3592/15625)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (3592/15625)⟩, ⟨36, true, (273/1250)⟩, ⟨379, true, (169453/1000000)⟩, ⟨369, true, (9463/50000)⟩, ⟨236, true, (14437/62500)⟩, ⟨578, true, (3213/31250)⟩, ⟨347, true, (113009/1000000)⟩, ⟨389, true, (2971/20000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 70, [74, 79, 72, 32, 10, 80, 54], ⟨156, true, (109541/500000)⟩⟩, ⟨.polynomial 31, [84, 74, 13, 79, 83, 75, 58], ⟨147, true, (62009/250000)⟩⟩, ⟨.polynomial 32, [84, 11, 13, 80, 15, 75, 59], ⟨479, true, (51593/250000)⟩⟩, ⟨.polynomial 35, [97, 75, 91, 17, 95, 77, 65], ⟨256, true, (192457/1000000)⟩⟩, ⟨.polynomial 71, [96, 46, 83, 20, 95, 76, 60], ⟨69, true, (103687/1000000)⟩⟩, ⟨.polynomial 72, [89, 24, 75, 19, 87, 79, 53], ⟨257, true, (44077/250000)⟩⟩, ⟨.polynomial 36, [37, 48, 85, 83, 19, 78, 62], ⟨469, true, (268113/1000000)⟩⟩, ⟨.polynomial 37, [3, 49, 86, 81, 39, 79, 63], ⟨569, true, (229629/1000000)⟩⟩]
def state19 : List Endpoint := [⟨569, true, (229629/1000000)⟩, ⟨469, true, (268113/1000000)⟩, ⟨257, true, (44077/250000)⟩, ⟨69, true, (103687/1000000)⟩, ⟨256, true, (192457/1000000)⟩, ⟨479, true, (51593/250000)⟩, ⟨147, true, (62009/250000)⟩, ⟨156, true, (109541/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 79, [23, 72, 21, 79, 41, 29, 55], ⟨278, true, (104039/500000)⟩⟩, ⟨.polynomial 73, [86, 73, 48, 80, 51, 30, 56], ⟨178, true, (64869/500000)⟩⟩, ⟨.polynomial 75, [98, 36, 9], ⟨15, true, (224007/500000)⟩⟩, ⟨.polynomial 52, [99, 6, 3], ⟨59, true, (106579/250000)⟩⟩, ⟨.polynomial 53, [32, 94, 18], ⟨234, true, (425313/1000000)⟩⟩, ⟨.polynomial 54, [17, 92, 16], ⟨239, true, (128313/250000)⟩⟩, ⟨.polynomial 56, [10, 93, 6], ⟨259, true, (257543/500000)⟩⟩, ⟨.polynomial 76, [13, 36, 5], ⟨148, true, (514843/1000000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (514843/1000000)⟩, ⟨259, true, (257543/500000)⟩, ⟨239, true, (128313/250000)⟩, ⟨234, true, (425313/1000000)⟩, ⟨59, true, (106579/250000)⟩, ⟨15, true, (224007/500000)⟩, ⟨178, true, (64869/500000)⟩, ⟨278, true, (104039/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [21, 41, 80], ⟨589, true, (417793/1000000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (224007/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [81, 91, 47, 35, 104, 60, 84], ⟨179, true, (121999/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [80, 18, 45, 107, 114, 103, 102], ⟨246, true, (134613/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [79, 12, 15, 108, 43, 14, 31], ⟨267, true, (173401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [79, 27, 103, 41, 115, 111, 110], ⟨57, true, (275049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [80, 28, 104, 42, 18, 32, 63], ⟨567, true, (188733/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 95, 47, 27, 34, 25, 4], ⟨679, true, (34539/200000)⟩⟩]
def state21 : List Endpoint := [⟨679, true, (34539/200000)⟩, ⟨567, true, (188733/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨267, true, (173401/1000000)⟩, ⟨246, true, (134613/500000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨13, true, (224007/500000)⟩, ⟨589, true, (417793/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨679, true, (34539/200000)⟩, ⟨567, true, (188733/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨267, true, (173401/1000000)⟩, ⟨246, true, (134613/500000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨13, true, (224007/500000)⟩, ⟨589, true, (417793/1000000)⟩, ⟨148, true, (514843/1000000)⟩, ⟨259, true, (257543/500000)⟩, ⟨239, true, (128313/250000)⟩, ⟨234, true, (425313/1000000)⟩, ⟨59, true, (106579/250000)⟩, ⟨178, true, (64869/500000)⟩, ⟨278, true, (104039/500000)⟩, ⟨469, true, (268113/1000000)⟩, ⟨479, true, (51593/250000)⟩, ⟨147, true, (62009/250000)⟩, ⟨146, true, (3592/15625)⟩, ⟨36, true, (273/1250)⟩, ⟨379, true, (169453/1000000)⟩, ⟨369, true, (9463/50000)⟩, ⟨236, true, (14437/62500)⟩, ⟨578, true, (3213/31250)⟩, ⟨347, true, (113009/1000000)⟩, ⟨138, true, (20543/125000)⟩, ⟨356, true, (45081/100000)⟩, ⟨137, true, (245599/1000000)⟩, ⟨478, true, (137069/1000000)⟩, ⟨126, true, (27961/250000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 34, 43, 45, 48, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 21, 68, 22, 80, 6, 75], ⟨16, true, (136847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [43, 19, 30, 5, 75, 65, 26], ⟨368, true, (57457/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [43, 30, 16, 73, 11, 59, 9], ⟨579, true, (226427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [43, 18, 71, 7, 75, 72], ⟨126, true, (55927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [42, 21, 31, 28, 87, 86, 84], ⟨27, true, (24569/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [42, 21, 25, 29, 66, 23, 59], ⟨167, true, (121977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 62, 33, 68, 70, 64, 14], ⟨478, true, (137759/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [42, 60, 23, 0, 18, 81, 17], ⟨237, true, (112317/500000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (112317/500000)⟩, ⟨478, true, (137759/1000000)⟩, ⟨167, true, (121977/1000000)⟩, ⟨27, true, (24569/200000)⟩, ⟨126, true, (55927/500000)⟩, ⟨579, true, (226427/1000000)⟩, ⟨368, true, (57457/500000)⟩, ⟨16, true, (136847/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [43, 61, 24, 1, 74, 33, 40], ⟨137, true, (247857/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 62, 6, 32, 35, 7, 30], ⟨367, true, (21569/125000)⟩⟩, ⟨.polynomial 60, [29, 9, 71], ⟨13, true, (448247/1000000)⟩⟩, ⟨.polynomial 0, [3, 82, 35], ⟨234, true, (430643/1000000)⟩⟩, ⟨.polynomial 1, [34, 8, 73], ⟨123, true, (217923/500000)⟩⟩, ⟨.polynomial 61, [17, 81, 28], ⟨249, true, (630339/1000000)⟩⟩, ⟨.polynomial 62, [10, 17, 8], ⟨127, true, (6363/15625)⟩⟩, ⟨.polynomial 3, [18, 83, 15], ⟨279, true, (54887/125000)⟩⟩]
def state23 : List Endpoint := [⟨279, true, (54887/125000)⟩, ⟨127, true, (6363/15625)⟩, ⟨249, true, (630339/1000000)⟩, ⟨123, true, (217923/500000)⟩, ⟨234, true, (430643/1000000)⟩, ⟨13, true, (448247/1000000)⟩, ⟨367, true, (21569/125000)⟩, ⟨137, true, (247857/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 63, [78, 6, 17], ⟨356, true, (90857/200000)⟩⟩, ⟨.polynomial 64, [79, 37, 14], ⟨359, true, (6111/12500)⟩⟩, ⟨.polynomial 80, [35, 11, 31], ⟨148, true, (515533/1000000)⟩⟩, ⟨.polynomial 7, [6, 83, 93, 85, 67], ⟨138, true, (165537/1000000)⟩⟩, ⟨.polynomial 78, [94, 40, 30, 80, 65], ⟨389, true, (19029/125000)⟩⟩, ⟨.polynomial 65, [88, 12, 87, 83, 57], ⟨347, true, (113327/1000000)⟩⟩, ⟨.polynomial 20, [43, 103, 90, 99, 32, 98, 71], ⟨236, true, (233657/1000000)⟩⟩, ⟨.polynomial 22, [84, 35, 77, 100, 55, 99, 74], ⟨369, true, (2379/12500)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (2379/12500)⟩, ⟨236, true, (233657/1000000)⟩, ⟨347, true, (113327/1000000)⟩, ⟨389, true, (19029/125000)⟩, ⟨138, true, (165537/1000000)⟩, ⟨148, true, (515533/1000000)⟩, ⟨359, true, (6111/12500)⟩, ⟨356, true, (90857/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 69, [84, 36, 77, 101, 3, 26, 74], ⟨379, true, (171407/1000000)⟩⟩, ⟨.polynomial 26, [102, 93, 8, 103, 101, 35, 64], ⟨36, true, (220357/1000000)⟩⟩, ⟨.polynomial 27, [92, 94, 87, 12, 91, 95, 70], ⟨146, true, (230273/1000000)⟩⟩, ⟨.polynomial 70, [90, 95, 88, 36, 10, 96, 71], ⟨156, true, (27573/125000)⟩⟩, ⟨.polynomial 31, [100, 90, 13, 95, 99, 91, 75], ⟨147, true, (124659/500000)⟩⟩, ⟨.polynomial 32, [100, 11, 13, 96, 15, 91, 76], ⟨479, true, (210253/1000000)⟩⟩, ⟨.polynomial 35, [111, 91, 106, 17, 109, 93, 82], ⟨256, true, (3873/20000)⟩⟩, ⟨.polynomial 71, [110, 63, 99, 20, 109, 92, 77], ⟨69, true, (26159/250000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (26159/250000)⟩, ⟨256, true, (3873/20000)⟩, ⟨479, true, (210253/1000000)⟩, ⟨147, true, (124659/500000)⟩, ⟨156, true, (27573/125000)⟩, ⟨146, true, (230273/1000000)⟩, ⟨36, true, (220357/1000000)⟩, ⟨379, true, (171407/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨69, true, (26159/250000)⟩, ⟨256, true, (3873/20000)⟩, ⟨479, true, (210253/1000000)⟩, ⟨147, true, (124659/500000)⟩, ⟨156, true, (27573/125000)⟩, ⟨146, true, (230273/1000000)⟩, ⟨36, true, (220357/1000000)⟩, ⟨379, true, (171407/1000000)⟩, ⟨369, true, (2379/12500)⟩, ⟨236, true, (233657/1000000)⟩, ⟨347, true, (113327/1000000)⟩, ⟨138, true, (165537/1000000)⟩, ⟨148, true, (515533/1000000)⟩, ⟨356, true, (90857/200000)⟩, ⟨279, true, (54887/125000)⟩, ⟨249, true, (630339/1000000)⟩, ⟨123, true, (217923/500000)⟩, ⟨234, true, (430643/1000000)⟩, ⟨137, true, (247857/1000000)⟩, ⟨237, true, (112317/500000)⟩, ⟨478, true, (137759/1000000)⟩, ⟨27, true, (24569/200000)⟩, ⟨126, true, (55927/500000)⟩, ⟨579, true, (226427/1000000)⟩, ⟨16, true, (136847/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨246, true, (134613/500000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨259, true, (257543/500000)⟩, ⟨239, true, (128313/250000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 23, 24, 25, 27, 28, 29, 31, 34, 36, 37, 41, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [73, 18, 59, 16, 71, 63, 38], ⟨257, true, (177689/1000000)⟩⟩, ⟨.polynomial 36, [27, 33, 69, 67, 16, 62, 47], ⟨469, true, (268577/1000000)⟩⟩, ⟨.polynomial 37, [3, 34, 70, 65, 30, 63, 48], ⟨569, true, (46221/200000)⟩⟩, ⟨.polynomial 43, [15, 65, 14, 62, 67, 59, 41], ⟨578, true, (51507/500000)⟩⟩, ⟨.polynomial 79, [21, 57, 19, 64, 33, 24, 41], ⟨278, true, (211591/1000000)⟩⟩, ⟨.polynomial 73, [71, 58, 35, 65, 37, 25, 42], ⟨178, true, (64949/500000)⟩⟩, ⟨.polynomial 75, [82, 30, 10], ⟨15, true, (450431/1000000)⟩⟩, ⟨.polynomial 52, [83, 7, 4], ⟨59, true, (428741/1000000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (428741/1000000)⟩, ⟨15, true, (450431/1000000)⟩, ⟨178, true, (64949/500000)⟩, ⟨278, true, (211591/1000000)⟩, ⟨578, true, (51507/500000)⟩, ⟨569, true, (46221/200000)⟩, ⟨469, true, (268577/1000000)⟩, ⟨257, true, (177689/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [27, 79, 18], ⟨234, true, (430961/1000000)⟩⟩, ⟨.polynomial 54, [18, 77, 17], ⟨239, true, (516977/1000000)⟩⟩, ⟨.polynomial 56, [11, 78, 7], ⟨259, true, (103551/200000)⟩⟩, ⟨.polynomial 76, [14, 31, 5], ⟨148, true, (20679/40000)⟩⟩, ⟨.polynomial 58, [8, 35, 65], ⟨589, true, (422441/1000000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (450431/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 18, 38, 90, 96, 87, 86], ⟨246, true, (269253/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [64, 12, 15, 91, 36, 14, 29], ⟨267, true, (176103/1000000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (176103/1000000)⟩, ⟨246, true, (269253/1000000)⟩, ⟨13, true, (450431/1000000)⟩, ⟨589, true, (422441/1000000)⟩, ⟨148, true, (20679/40000)⟩, ⟨259, true, (103551/200000)⟩, ⟨239, true, (516977/1000000)⟩, ⟨234, true, (430961/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [64, 26, 87, 35, 17, 29, 47], ⟨567, true, (11841/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 78, 39, 26, 31, 24, 44], ⟨679, true, (35011/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 26, 86, 27, 98, 4, 93], ⟨16, true, (27429/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [61, 24, 41, 4, 93, 83, 30], ⟨368, true, (57641/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [61, 40, 15, 91, 9, 77, 7], ⟨579, true, (2851/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [61, 19, 89, 6, 93, 90], ⟨126, true, (55929/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [60, 25, 40, 32, 105, 104, 102], ⟨27, true, (123119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [60, 25, 30, 33, 84, 28, 77], ⟨167, true, (61197/500000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (61197/500000)⟩, ⟨27, true, (123119/1000000)⟩, ⟨126, true, (55929/500000)⟩, ⟨579, true, (2851/12500)⟩, ⟨368, true, (57641/500000)⟩, ⟨16, true, (27429/200000)⟩, ⟨679, true, (35011/200000)⟩, ⟨567, true, (11841/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 80, 42, 86, 88, 82, 12], ⟨478, true, (27597/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [60, 78, 27, 0, 16, 99, 15], ⟨237, true, (45263/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [61, 79, 28, 1, 92, 37, 58], ⟨137, true, (248649/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 80, 6, 23, 40, 7, 35], ⟨367, true, (43369/250000)⟩⟩, ⟨.polynomial 60, [34, 9, 89], ⟨13, true, (225251/500000)⟩⟩, ⟨.polynomial 0, [3, 100, 39], ⟨234, true, (216321/500000)⟩⟩, ⟨.polynomial 1, [39, 8, 91], ⟨123, true, (87703/200000)⟩⟩, ⟨.polynomial 81, [102, 26, 6], ⟨248, true, (27661/62500)⟩⟩]
def state29 : List Endpoint := [⟨248, true, (27661/62500)⟩, ⟨123, true, (87703/200000)⟩, ⟨234, true, (216321/500000)⟩, ⟨13, true, (225251/500000)⟩, ⟨367, true, (43369/250000)⟩, ⟨137, true, (248649/1000000)⟩, ⟨237, true, (45263/200000)⟩, ⟨478, true, (27597/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨248, true, (27661/62500)⟩, ⟨123, true, (87703/200000)⟩, ⟨234, true, (216321/500000)⟩, ⟨13, true, (225251/500000)⟩, ⟨367, true, (43369/250000)⟩, ⟨137, true, (248649/1000000)⟩, ⟨237, true, (45263/200000)⟩, ⟨478, true, (27597/200000)⟩, ⟨167, true, (61197/500000)⟩, ⟨27, true, (123119/1000000)⟩, ⟨126, true, (55929/500000)⟩, ⟨579, true, (2851/12500)⟩, ⟨16, true, (27429/200000)⟩, ⟨679, true, (35011/200000)⟩, ⟨567, true, (11841/62500)⟩, ⟨267, true, (176103/1000000)⟩, ⟨246, true, (269253/1000000)⟩, ⟨259, true, (103551/200000)⟩, ⟨239, true, (516977/1000000)⟩, ⟨59, true, (428741/1000000)⟩, ⟨469, true, (268577/1000000)⟩, ⟨379, true, (171407/1000000)⟩, ⟨369, true, (2379/12500)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 22, 24, 30, 39, 40, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 61, [16, 63, 20], ⟨249, true, (63083/100000)⟩⟩, ⟨.polynomial 62, [11, 16, 9], ⟨127, true, (82071/200000)⟩⟩, ⟨.polynomial 3, [17, 65, 15], ⟨279, true, (222079/500000)⟩⟩, ⟨.polynomial 63, [60, 7, 17], ⟨356, true, (113983/250000)⟩⟩, ⟨.polynomial 64, [61, 25, 15], ⟨359, true, (492487/1000000)⟩⟩, ⟨.polynomial 7, [6, 64, 74, 66, 48], ⟨138, true, (165913/1000000)⟩⟩, ⟨.polynomial 78, [75, 27, 24, 61, 46], ⟨389, true, (153499/1000000)⟩⟩, ⟨.polynomial 65, [69, 12, 68, 64, 38], ⟨347, true, (113439/1000000)⟩⟩]
def state30 : List Endpoint := [⟨347, true, (113439/1000000)⟩, ⟨389, true, (153499/1000000)⟩, ⟨138, true, (165913/1000000)⟩, ⟨359, true, (492487/1000000)⟩, ⟨356, true, (113983/250000)⟩, ⟨279, true, (222079/500000)⟩, ⟨127, true, (82071/200000)⟩, ⟨249, true, (63083/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [30, 84, 71, 80, 26, 79, 52], ⟨236, true, (117251/500000)⟩⟩, ⟨.polynomial 22, [65, 28, 58, 81, 36, 80, 55], ⟨369, true, (95331/500000)⟩⟩, ⟨.polynomial 69, [65, 29, 58, 82, 3, 33, 55], ⟨379, true, (86031/500000)⟩⟩, ⟨.polynomial 82, [68, 11, 66, 79, 39, 77, 54], ⟨578, true, (103247/1000000)⟩⟩, ⟨.polynomial 26, [84, 75, 8, 85, 83, 30, 46], ⟨36, true, (3454/15625)⟩⟩, ⟨.polynomial 27, [74, 76, 69, 12, 73, 77, 52], ⟨146, true, (115167/500000)⟩⟩, ⟨.polynomial 70, [72, 77, 70, 31, 10, 78, 53], ⟨156, true, (6911/31250)⟩⟩, ⟨.polynomial 31, [82, 72, 13, 77, 81, 73, 57], ⟨147, true, (24983/100000)⟩⟩]
def state31 : List Endpoint := [⟨147, true, (24983/100000)⟩, ⟨156, true, (6911/31250)⟩, ⟨146, true, (115167/500000)⟩, ⟨36, true, (3454/15625)⟩, ⟨578, true, (103247/1000000)⟩, ⟨379, true, (86031/500000)⟩, ⟨369, true, (95331/500000)⟩, ⟨236, true, (117251/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 32, [82, 11, 13, 78, 15, 73, 58], ⟨479, true, (211589/1000000)⟩⟩, ⟨.polynomial 35, [93, 73, 88, 18, 91, 75, 64], ⟨256, true, (97013/500000)⟩⟩, ⟨.polynomial 71, [92, 45, 81, 21, 91, 74, 59], ⟨69, true, (104953/1000000)⟩⟩, ⟨.polynomial 72, [87, 24, 73, 20, 85, 77, 52], ⟨257, true, (89071/500000)⟩⟩, ⟨.polynomial 36, [36, 47, 83, 81, 19, 76, 61], ⟨469, true, (134327/500000)⟩⟩, ⟨.polynomial 37, [3, 48, 84, 79, 38, 77, 62], ⟨569, true, (115793/500000)⟩⟩, ⟨.polynomial 79, [24, 70, 21, 77, 40, 29, 54], ⟨278, true, (212667/1000000)⟩⟩, ⟨.polynomial 73, [84, 71, 48, 78, 50, 30, 55], ⟨178, true, (129951/1000000)⟩⟩]
def state32 : List Endpoint := [⟨178, true, (129951/1000000)⟩, ⟨278, true, (212667/1000000)⟩, ⟨569, true, (115793/500000)⟩, ⟨469, true, (134327/500000)⟩, ⟨257, true, (89071/500000)⟩, ⟨69, true, (104953/1000000)⟩, ⟨256, true, (97013/500000)⟩, ⟨479, true, (211589/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 75, [95, 36, 9], ⟨15, true, (451297/1000000)⟩⟩, ⟨.polynomial 52, [96, 6, 3], ⟨59, true, (429539/1000000)⟩⟩, ⟨.polynomial 53, [32, 92, 18], ⟨234, true, (216377/500000)⟩⟩, ⟨.polynomial 54, [18, 90, 17], ⟨239, true, (129541/250000)⟩⟩, ⟨.polynomial 56, [10, 91, 6], ⟨259, true, (129653/250000)⟩⟩, ⟨.polynomial 76, [13, 36, 5], ⟨148, true, (258883/500000)⟩⟩, ⟨.polynomial 58, [18, 41, 78], ⟨589, true, (424327/1000000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (451297/1000000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (451297/1000000)⟩, ⟨589, true, (424327/1000000)⟩, ⟨148, true, (258883/500000)⟩, ⟨259, true, (129653/250000)⟩, ⟨239, true, (129541/250000)⟩, ⟨234, true, (216377/500000)⟩, ⟨59, true, (429539/1000000)⟩, ⟨15, true, (451297/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [78, 17, 44, 103, 109, 100, 99], ⟨246, true, (269263/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [77, 11, 14, 104, 42, 13, 30], ⟨267, true, (88553/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [77, 26, 100, 40, 16, 30, 60], ⟨567, true, (94881/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 91, 45, 26, 32, 24, 59], ⟨679, true, (175879/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [75, 26, 99, 27, 111, 4, 106], ⟨16, true, (34313/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [74, 23, 47, 4, 106, 96, 31], ⟨368, true, (115399/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [74, 45, 15, 104, 9, 90, 7], ⟨579, true, (228671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [74, 18, 102, 6, 106, 103], ⟨126, true, (111859/1000000)⟩⟩]
def state34 : List Endpoint := [⟨126, true, (111859/1000000)⟩, ⟨579, true, (228671/1000000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨16, true, (34313/250000)⟩, ⟨679, true, (175879/1000000)⟩, ⟨567, true, (94881/500000)⟩, ⟨267, true, (88553/500000)⟩, ⟨246, true, (269263/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨126, true, (111859/1000000)⟩, ⟨579, true, (228671/1000000)⟩, ⟨368, true, (115399/1000000)⟩, ⟨16, true, (34313/250000)⟩, ⟨679, true, (175879/1000000)⟩, ⟨567, true, (94881/500000)⟩, ⟨267, true, (88553/500000)⟩, ⟨246, true, (269263/1000000)⟩, ⟨148, true, (258883/500000)⟩, ⟨259, true, (129653/250000)⟩, ⟨239, true, (129541/250000)⟩, ⟨234, true, (216377/500000)⟩, ⟨59, true, (429539/1000000)⟩, ⟨278, true, (212667/1000000)⟩, ⟨469, true, (134327/500000)⟩, ⟨479, true, (211589/1000000)⟩, ⟨147, true, (24983/100000)⟩, ⟨146, true, (115167/500000)⟩, ⟨36, true, (3454/15625)⟩, ⟨578, true, (103247/1000000)⟩, ⟨379, true, (86031/500000)⟩, ⟨369, true, (95331/500000)⟩, ⟨236, true, (117251/500000)⟩, ⟨347, true, (113439/1000000)⟩, ⟨138, true, (165913/1000000)⟩, ⟨356, true, (113983/250000)⟩, ⟨137, true, (248649/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 17, 19, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 36, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [37, 16, 26, 23, 81, 80, 78], ⟨27, true, (7701/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [37, 16, 21, 24, 60, 18, 53], ⟨167, true, (122519/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 56, 28, 62, 64, 58, 10], ⟨478, true, (138069/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [37, 54, 18, 0, 14, 75, 13], ⟨237, true, (113429/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [38, 55, 19, 1, 68, 28, 35], ⟨137, true, (248899/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [38, 56, 6, 24, 30, 7, 26], ⟨367, true, (21733/125000)⟩⟩, ⟨.polynomial 60, [24, 9, 65], ⟨13, true, (112827/250000)⟩⟩, ⟨.polynomial 0, [3, 76, 30], ⟨234, true, (433297/1000000)⟩⟩]
def state35 : List Endpoint := [⟨234, true, (433297/1000000)⟩, ⟨13, true, (112827/250000)⟩, ⟨367, true, (21733/125000)⟩, ⟨137, true, (248899/1000000)⟩, ⟨237, true, (113429/500000)⟩, ⟨478, true, (138069/1000000)⟩, ⟨167, true, (122519/1000000)⟩, ⟨27, true, (7701/62500)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 1, [30, 8, 67], ⟨123, true, (439361/1000000)⟩⟩, ⟨.polynomial 81, [78, 22, 6], ⟨248, true, (55467/125000)⟩⟩, ⟨.polynomial 61, [17, 76, 24], ⟨249, true, (630917/1000000)⟩⟩, ⟨.polynomial 62, [11, 17, 9], ⟨127, true, (102871/250000)⟩⟩, ⟨.polynomial 3, [18, 78, 16], ⟨279, true, (89197/200000)⟩⟩, ⟨.polynomial 63, [73, 7, 18], ⟨356, true, (228313/500000)⟩⟩, ⟨.polynomial 64, [74, 34, 15], ⟨359, true, (493733/1000000)⟩⟩, ⟨.polynomial 7, [6, 77, 87, 79, 61], ⟨138, true, (10377/62500)⟩⟩]
def state36 : List Endpoint := [⟨138, true, (10377/62500)⟩, ⟨359, true, (493733/1000000)⟩, ⟨356, true, (228313/500000)⟩, ⟨279, true, (89197/200000)⟩, ⟨127, true, (102871/250000)⟩, ⟨249, true, (630917/1000000)⟩, ⟨248, true, (55467/125000)⟩, ⟨123, true, (439361/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 78, [88, 36, 26, 74, 59], ⟨389, true, (153909/1000000)⟩⟩, ⟨.polynomial 65, [82, 12, 81, 77, 52], ⟨347, true, (56737/500000)⟩⟩, ⟨.polynomial 20, [39, 97, 84, 93, 28, 92, 65], ⟨236, true, (58693/250000)⟩⟩, ⟨.polynomial 22, [78, 31, 71, 94, 50, 93, 68], ⟨369, true, (95387/500000)⟩⟩, ⟨.polynomial 69, [78, 32, 71, 95, 3, 47, 68], ⟨379, true, (6891/40000)⟩⟩, ⟨.polynomial 82, [81, 11, 79, 92, 53, 90, 67], ⟨578, true, (10341/100000)⟩⟩, ⟨.polynomial 27, [86, 88, 81, 11, 85, 89, 64], ⟨146, true, (28793/125000)⟩⟩, ⟨.polynomial 70, [84, 89, 82, 32, 9, 90, 65], ⟨156, true, (110679/500000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (110679/500000)⟩, ⟨146, true, (28793/125000)⟩, ⟨578, true, (10341/100000)⟩, ⟨379, true, (6891/40000)⟩, ⟨369, true, (95387/500000)⟩, ⟨236, true, (58693/250000)⟩, ⟨347, true, (56737/500000)⟩, ⟨389, true, (153909/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 31, [94, 84, 12, 89, 93, 85, 69], ⟨147, true, (50003/200000)⟩⟩, ⟨.polynomial 32, [94, 10, 12, 90, 14, 85, 70], ⟨479, true, (106027/500000)⟩⟩, ⟨.polynomial 35, [105, 85, 100, 17, 103, 87, 76], ⟨256, true, (38829/200000)⟩⟩, ⟨.polynomial 71, [104, 58, 93, 20, 103, 86, 71], ⟨69, true, (105067/1000000)⟩⟩, ⟨.polynomial 72, [99, 23, 85, 19, 97, 89, 65], ⟨257, true, (35657/200000)⟩⟩, ⟨.polynomial 36, [36, 60, 95, 93, 18, 88, 73], ⟨469, true, (268669/1000000)⟩⟩, ⟨.polynomial 37, [3, 61, 96, 91, 39, 89, 74], ⟨569, true, (231741/1000000)⟩⟩, ⟨.polynomial 79, [23, 82, 20, 89, 41, 28, 67], ⟨278, true, (213013/1000000)⟩⟩]
def state38 : List Endpoint := [⟨278, true, (213013/1000000)⟩, ⟨569, true, (231741/1000000)⟩, ⟨469, true, (268669/1000000)⟩, ⟨257, true, (35657/200000)⟩, ⟨69, true, (105067/1000000)⟩, ⟨256, true, (38829/200000)⟩, ⟨479, true, (106027/500000)⟩, ⟨147, true, (50003/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨278, true, (213013/1000000)⟩, ⟨569, true, (231741/1000000)⟩, ⟨469, true, (268669/1000000)⟩, ⟨257, true, (35657/200000)⟩, ⟨69, true, (105067/1000000)⟩, ⟨256, true, (38829/200000)⟩, ⟨479, true, (106027/500000)⟩, ⟨147, true, (50003/200000)⟩, ⟨156, true, (110679/500000)⟩, ⟨146, true, (28793/125000)⟩, ⟨578, true, (10341/100000)⟩, ⟨379, true, (6891/40000)⟩, ⟨369, true, (95387/500000)⟩, ⟨236, true, (58693/250000)⟩, ⟨347, true, (56737/500000)⟩, ⟨138, true, (10377/62500)⟩, ⟨356, true, (228313/500000)⟩, ⟨279, true, (89197/200000)⟩, ⟨137, true, (248899/1000000)⟩, ⟨237, true, (113429/500000)⟩, ⟨478, true, (138069/1000000)⟩, ⟨27, true, (7701/62500)⟩, ⟨126, true, (111859/1000000)⟩, ⟨579, true, (228671/1000000)⟩, ⟨16, true, (34313/250000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 27, 28, 29, 31, 32, 33, 35, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 73, [62, 49, 27, 56, 29, 20, 34], ⟨178, true, (12997/100000)⟩⟩, ⟨.polynomial 75, [73, 25, 9], ⟨15, true, (45161/100000)⟩⟩, ⟨.polynomial 52, [74, 6, 3], ⟨59, true, (26863/62500)⟩⟩, ⟨.polynomial 53, [22, 70, 17], ⟨234, true, (108333/250000)⟩⟩, ⟨.polynomial 83, [17, 26, 61], ⟨123, true, (439631/1000000)⟩⟩, ⟨.polynomial 54, [18, 69, 17], ⟨239, true, (259273/500000)⟩⟩, ⟨.polynomial 56, [11, 70, 7], ⟨259, true, (259443/500000)⟩⟩, ⟨.polynomial 76, [14, 27, 6], ⟨148, true, (259027/500000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (259027/500000)⟩, ⟨259, true, (259443/500000)⟩, ⟨239, true, (259273/500000)⟩, ⟨123, true, (439631/1000000)⟩, ⟨234, true, (108333/250000)⟩, ⟨59, true, (26863/62500)⟩, ⟨15, true, (45161/100000)⟩, ⟨178, true, (12997/100000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 58, [18, 31, 57], ⟨589, true, (425081/1000000)⟩⟩, ⟨.polynomial 77, [7], ⟨13, true, (45161/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [57, 18, 34, 82, 88, 79, 78], ⟨246, true, (269267/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [56, 12, 15, 83, 32, 14, 28], ⟨267, true, (22183/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [56, 26, 79, 31, 17, 28, 40], ⟨567, true, (47471/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 70, 35, 26, 30, 24, 39], ⟨679, true, (176173/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 26, 78, 27, 90, 4, 85], ⟨16, true, (137291/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [53, 24, 37, 4, 85, 75, 30], ⟨368, true, (28859/250000)⟩⟩]
def state40 : List Endpoint := [⟨368, true, (28859/250000)⟩, ⟨16, true, (137291/1000000)⟩, ⟨679, true, (176173/1000000)⟩, ⟨567, true, (47471/250000)⟩, ⟨267, true, (22183/125000)⟩, ⟨246, true, (269267/1000000)⟩, ⟨13, true, (45161/100000)⟩, ⟨589, true, (425081/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [53, 36, 16, 83, 9, 69, 7], ⟨579, true, (28611/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [52, 24, 35, 31, 96, 95, 93], ⟨27, true, (61623/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [52, 24, 29, 32, 75, 27, 68], ⟨167, true, (61279/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 71, 37, 77, 79, 73, 11], ⟨478, true, (1381/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [52, 69, 26, 0, 16, 90, 14], ⟨237, true, (45407/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 70, 27, 1, 83, 36, 50], ⟨137, true, (124489/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [53, 71, 5, 32, 38, 6, 34], ⟨367, true, (87011/500000)⟩⟩, ⟨.polynomial 0, [2, 90, 37], ⟨234, true, (433509/1000000)⟩⟩]
def state41 : List Endpoint := [⟨234, true, (433509/1000000)⟩, ⟨367, true, (87011/500000)⟩, ⟨137, true, (124489/500000)⟩, ⟨237, true, (45407/200000)⟩, ⟨478, true, (1381/10000)⟩, ⟨167, true, (61279/500000)⟩, ⟨27, true, (61623/500000)⟩, ⟨579, true, (28611/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 81, [91, 24, 4], ⟨248, true, (444113/1000000)⟩⟩, ⟨.polynomial 61, [14, 89, 27], ⟨249, true, (78867/125000)⟩⟩, ⟨.polynomial 62, [48, 14, 7], ⟨127, true, (411881/1000000)⟩⟩, ⟨.polynomial 3, [15, 91, 13], ⟨279, true, (446637/1000000)⟩⟩, ⟨.polynomial 63, [86, 5, 15], ⟨356, true, (228453/500000)⟩⟩, ⟨.polynomial 64, [87, 40, 12], ⟨359, true, (494163/1000000)⟩⟩, ⟨.polynomial 7, [25, 90, 100, 92, 74], ⟨138, true, (16607/100000)⟩⟩, ⟨.polynomial 78, [101, 42, 25, 87, 72], ⟨389, true, (77021/500000)⟩⟩]
def state42 : List Endpoint := [⟨389, true, (77021/500000)⟩, ⟨138, true, (16607/100000)⟩, ⟨359, true, (494163/1000000)⟩, ⟨356, true, (228453/500000)⟩, ⟨279, true, (446637/1000000)⟩, ⟨127, true, (411881/1000000)⟩, ⟨249, true, (78867/125000)⟩, ⟨248, true, (444113/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨389, true, (77021/500000)⟩, ⟨138, true, (16607/100000)⟩, ⟨359, true, (494163/1000000)⟩, ⟨356, true, (228453/500000)⟩, ⟨279, true, (446637/1000000)⟩, ⟨127, true, (411881/1000000)⟩, ⟨249, true, (78867/125000)⟩, ⟨248, true, (444113/1000000)⟩, ⟨234, true, (433509/1000000)⟩, ⟨137, true, (124489/500000)⟩, ⟨237, true, (45407/200000)⟩, ⟨478, true, (1381/10000)⟩, ⟨27, true, (61623/500000)⟩, ⟨579, true, (28611/125000)⟩, ⟨16, true, (137291/1000000)⟩, ⟨246, true, (269267/1000000)⟩, ⟨13, true, (45161/100000)⟩, ⟨259, true, (259443/500000)⟩, ⟨239, true, (259273/500000)⟩, ⟨123, true, (439631/1000000)⟩, ⟨59, true, (26863/62500)⟩, ⟨369, true, (95387/500000)⟩, ⟨126, true, (111859/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 21, 22, 25, 26, 27, 29, 44, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [61, 9, 60, 56, 31], ⟨347, true, (22697/200000)⟩⟩, ⟨.polynomial 20, [22, 76, 63, 72, 19, 71, 44], ⟨236, true, (11743/50000)⟩⟩, ⟨.polynomial 22, [57, 22, 50, 73, 29, 72, 47], ⟨369, true, (47703/250000)⟩⟩, ⟨.polynomial 69, [57, 23, 50, 74, 3, 26, 47], ⟨379, true, (86173/500000)⟩⟩, ⟨.polynomial 82, [60, 11, 58, 71, 32, 69, 46], ⟨578, true, (103463/1000000)⟩⟩, ⟨.polynomial 27, [65, 67, 60, 11, 64, 68, 43], ⟨146, true, (230347/1000000)⟩⟩, ⟨.polynomial 70, [63, 68, 61, 23, 9, 69, 44], ⟨156, true, (27679/125000)⟩⟩, ⟨.polynomial 31, [73, 63, 12, 68, 72, 64, 48], ⟨147, true, (1563/6250)⟩⟩]
def state43 : List Endpoint := [⟨147, true, (1563/6250)⟩, ⟨156, true, (27679/125000)⟩, ⟨146, true, (230347/1000000)⟩, ⟨578, true, (103463/1000000)⟩, ⟨379, true, (86173/500000)⟩, ⟨369, true, (47703/250000)⟩, ⟨236, true, (11743/50000)⟩, ⟨347, true, (22697/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 32, [73, 10, 12, 69, 14, 64, 49], ⟨479, true, (26527/125000)⟩⟩, ⟨.polynomial 35, [84, 64, 79, 28, 82, 66, 55], ⟨256, true, (194183/1000000)⟩⟩, ⟨.polynomial 71, [83, 37, 72, 26, 82, 65, 50], ⟨69, true, (10511/100000)⟩⟩, ⟨.polynomial 72, [78, 20, 64, 30, 76, 68, 44], ⟨257, true, (17833/100000)⟩⟩, ⟨.polynomial 36, [27, 39, 74, 72, 18, 67, 52], ⟨469, true, (268673/1000000)⟩⟩, ⟨.polynomial 37, [3, 40, 75, 70, 30, 68, 53], ⟨569, true, (23179/100000)⟩⟩, ⟨.polynomial 79, [22, 61, 20, 68, 32, 25, 46], ⟨278, true, (341/1600)⟩⟩, ⟨.polynomial 73, [75, 62, 40, 69, 42, 26, 47], ⟨178, true, (129977/1000000)⟩⟩]
def state44 : List Endpoint := [⟨178, true, (129977/1000000)⟩, ⟨278, true, (341/1600)⟩, ⟨569, true, (23179/100000)⟩, ⟨469, true, (268673/1000000)⟩, ⟨257, true, (17833/100000)⟩, ⟨69, true, (10511/100000)⟩, ⟨256, true, (194183/1000000)⟩, ⟨479, true, (26527/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [86, 30, 9], ⟨15, true, (451723/1000000)⟩⟩, ⟨.polynomial 52, [87, 6, 3], ⟨59, true, (4299/10000)⟩⟩, ⟨.polynomial 53, [28, 83, 17], ⟨234, true, (5419/12500)⟩⟩, ⟨.polynomial 83, [17, 41, 74], ⟨123, true, (439719/1000000)⟩⟩, ⟨.polynomial 54, [18, 82, 17], ⟨239, true, (32417/62500)⟩⟩, ⟨.polynomial 56, [11, 83, 7], ⟨259, true, (518973/1000000)⟩⟩, ⟨.polynomial 76, [14, 33, 6], ⟨148, true, (518157/1000000)⟩⟩, ⟨.polynomial 58, [18, 36, 70], ⟨589, true, (425351/1000000)⟩⟩]
def state45 : List Endpoint := [⟨589, true, (425351/1000000)⟩, ⟨148, true, (518157/1000000)⟩, ⟨259, true, (518973/1000000)⟩, ⟨239, true, (32417/62500)⟩, ⟨123, true, (439719/1000000)⟩, ⟨234, true, (5419/12500)⟩, ⟨59, true, (4299/10000)⟩, ⟨15, true, (451723/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 77, [7], ⟨13, true, (451723/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [70, 18, 39, 95, 101, 92, 91], ⟨246, true, (67317/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [69, 12, 15, 96, 38, 14, 30], ⟨267, true, (44397/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [69, 26, 92, 37, 17, 30, 53], ⟨567, true, (189931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 83, 50, 26, 32, 24, 52], ⟨679, true, (176277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 26, 91, 27, 103, 4, 98], ⟨16, true, (27461/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [66, 24, 52, 4, 98, 88, 31], ⟨368, true, (115447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [66, 42, 16, 96, 9, 82, 7], ⟨579, true, (45793/200000)⟩⟩]
def state46 : List Endpoint := [⟨579, true, (45793/200000)⟩, ⟨368, true, (115447/1000000)⟩, ⟨16, true, (27461/200000)⟩, ⟨679, true, (176277/1000000)⟩, ⟨567, true, (189931/1000000)⟩, ⟨267, true, (44397/250000)⟩, ⟨246, true, (67317/250000)⟩, ⟨13, true, (451723/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [65, 24, 41, 31, 109, 108, 106], ⟨27, true, (15407/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 24, 29, 32, 88, 27, 81], ⟨167, true, (12257/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 84, 43, 90, 92, 86, 11], ⟨478, true, (138111/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [65, 82, 26, 0, 16, 103, 14], ⟨237, true, (113547/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [66, 83, 27, 1, 96, 37, 63], ⟨137, true, (249003/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 84, 5, 32, 40, 6, 34], ⟨367, true, (544/3125)⟩⟩, ⟨.polynomial 0, [2, 103, 37], ⟨234, true, (433579/1000000)⟩⟩, ⟨.polynomial 81, [104, 24, 4], ⟨248, true, (111059/250000)⟩⟩]
def state47 : List Endpoint := [⟨248, true, (111059/250000)⟩, ⟨234, true, (433579/1000000)⟩, ⟨367, true, (544/3125)⟩, ⟨137, true, (249003/1000000)⟩, ⟨237, true, (113547/500000)⟩, ⟨478, true, (138111/1000000)⟩, ⟨167, true, (12257/100000)⟩, ⟨27, true, (15407/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨248, true, (111059/250000)⟩, ⟨234, true, (433579/1000000)⟩, ⟨367, true, (544/3125)⟩, ⟨137, true, (249003/1000000)⟩, ⟨237, true, (113547/500000)⟩, ⟨478, true, (138111/1000000)⟩, ⟨167, true, (12257/100000)⟩, ⟨27, true, (15407/125000)⟩, ⟨579, true, (45793/200000)⟩, ⟨16, true, (27461/200000)⟩, ⟨679, true, (176277/1000000)⟩, ⟨567, true, (189931/1000000)⟩, ⟨267, true, (44397/250000)⟩, ⟨246, true, (67317/250000)⟩, ⟨13, true, (451723/1000000)⟩, ⟨259, true, (518973/1000000)⟩, ⟨239, true, (32417/62500)⟩, ⟨123, true, (439719/1000000)⟩, ⟨59, true, (4299/10000)⟩, ⟨469, true, (268673/1000000)⟩, ⟨146, true, (230347/1000000)⟩, ⟨379, true, (86173/500000)⟩, ⟨369, true, (47703/250000)⟩, ⟨126, true, (111859/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨149, true, (6533/62500)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (36226134733/125000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 27, 34, 36, 37, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 61, [13, 63, 19], ⟨249, true, (630941/1000000)⟩⟩, ⟨.polynomial 62, [24, 13, 7], ⟨127, true, (412017/1000000)⟩⟩, ⟨.polynomial 3, [14, 65, 12], ⟨279, true, (89373/200000)⟩⟩, ⟨.polynomial 63, [60, 5, 14], ⟨356, true, (457011/1000000)⟩⟩, ⟨.polynomial 64, [61, 25, 12], ⟨359, true, (494311/1000000)⟩⟩, ⟨.polynomial 7, [22, 64, 74, 66, 48], ⟨138, true, (83041/500000)⟩⟩, ⟨.polynomial 78, [75, 27, 22, 61, 46], ⟨389, true, (77043/500000)⟩⟩, ⟨.polynomial 65, [69, 10, 68, 64, 39], ⟨347, true, (7093/62500)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (7093/62500)⟩, ⟨389, true, (77043/500000)⟩, ⟨138, true, (83041/500000)⟩, ⟨359, true, (494311/1000000)⟩, ⟨356, true, (457011/1000000)⟩, ⟨279, true, (89373/200000)⟩, ⟨127, true, (412017/1000000)⟩, ⟨249, true, (630941/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 20, [30, 84, 71, 80, 24, 79, 52], ⟨236, true, (234889/1000000)⟩⟩, ⟨.polynomial 22, [65, 27, 58, 81, 37, 80, 55], ⟨369, true, (7633/40000)⟩⟩, ⟨.polynomial 69, [65, 28, 58, 82, 3, 34, 55], ⟨379, true, (172369/1000000)⟩⟩, ⟨.polynomial 82, [68, 11, 66, 79, 40, 77, 54], ⟨578, true, (103481/1000000)⟩⟩, ⟨.polynomial 70, [70, 75, 68, 27, 8, 76, 51], ⟨156, true, (110729/500000)⟩⟩, ⟨.polynomial 31, [80, 70, 11, 75, 79, 71, 55], ⟨147, true, (250103/1000000)⟩⟩, ⟨.polynomial 32, [80, 9, 11, 76, 13, 71, 56], ⟨479, true, (13267/62500)⟩⟩, ⟨.polynomial 35, [91, 71, 86, 32, 89, 73, 62], ⟨256, true, (48549/250000)⟩⟩]
def state49 : List Endpoint := [⟨256, true, (48549/250000)⟩, ⟨479, true, (13267/62500)⟩, ⟨147, true, (250103/1000000)⟩, ⟨156, true, (110729/500000)⟩, ⟨578, true, (103481/1000000)⟩, ⟨379, true, (172369/1000000)⟩, ⟨369, true, (7633/40000)⟩, ⟨236, true, (234889/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 71, [90, 44, 79, 30, 89, 72, 57], ⟨69, true, (841/8000)⟩⟩, ⟨.polynomial 72, [85, 20, 71, 34, 83, 75, 51], ⟨257, true, (35669/200000)⟩⟩, ⟨.polynomial 36, [31, 46, 81, 79, 17, 74, 59], ⟨469, true, (134337/500000)⟩⟩, ⟨.polynomial 37, [3, 47, 82, 77, 34, 75, 60], ⟨569, true, (115903/500000)⟩⟩, ⟨.polynomial 79, [21, 68, 19, 75, 36, 25, 53], ⟨278, true, (213163/1000000)⟩⟩, ⟨.polynomial 73, [82, 69, 47, 76, 49, 26, 54], ⟨178, true, (6499/50000)⟩⟩, ⟨.polynomial 75, [93, 31, 9], ⟨15, true, (451763/1000000)⟩⟩, ⟨.polynomial 52, [94, 6, 3], ⟨59, true, (429931/1000000)⟩⟩]
def state50 : List Endpoint := [⟨59, true, (429931/1000000)⟩, ⟨15, true, (451763/1000000)⟩, ⟨178, true, (6499/50000)⟩, ⟨278, true, (213163/1000000)⟩, ⟨569, true, (115903/500000)⟩, ⟨469, true, (134337/500000)⟩, ⟨257, true, (35669/200000)⟩, ⟨69, true, (841/8000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [28, 90, 16], ⟨234, true, (216791/500000)⟩⟩, ⟨.polynomial 54, [16, 88, 15], ⟨239, true, (259357/500000)⟩⟩, ⟨.polynomial 56, [10, 89, 6], ⟨259, true, (259501/500000)⟩⟩, ⟨.polynomial 76, [13, 32, 5], ⟨148, true, (259097/500000)⟩⟩, ⟨.polynomial 58, [16, 36, 76], ⟨589, true, (212723/500000)⟩⟩, ⟨.polynomial 77, [6], ⟨13, true, (451763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [76, 17, 39, 101, 107, 98, 97], ⟨246, true, (269269/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [75, 11, 14, 102, 38, 13, 28], ⟨267, true, (17763/100000)⟩⟩]
def state51 : List Endpoint := [⟨267, true, (17763/100000)⟩, ⟨246, true, (269269/1000000)⟩, ⟨13, true, (451763/1000000)⟩, ⟨589, true, (212723/500000)⟩, ⟨148, true, (259097/500000)⟩, ⟨259, true, (259501/500000)⟩, ⟨239, true, (259357/500000)⟩, ⟨234, true, (216791/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [75, 24, 98, 36, 16, 28, 59], ⟨567, true, (47487/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 89, 56, 24, 30, 22, 58], ⟨679, true, (176313/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [73, 24, 97, 25, 109, 4, 104], ⟨16, true, (13731/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [72, 55, 58, 4, 104, 94, 29], ⟨368, true, (115451/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [72, 41, 15, 102, 9, 88, 7], ⟨579, true, (228991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [72, 18, 100, 6, 104, 101], ⟨126, true, (5593/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [72, 24, 41, 30, 116, 115, 113], ⟨27, true, (123259/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [71, 90, 42, 96, 98, 92, 11], ⟨478, true, (27623/200000)⟩⟩]
def state52 : List Endpoint := [⟨478, true, (27623/200000)⟩, ⟨27, true, (123259/1000000)⟩, ⟨126, true, (5593/50000)⟩, ⟨579, true, (228991/1000000)⟩, ⟨368, true, (115451/1000000)⟩, ⟨16, true, (13731/100000)⟩, ⟨679, true, (176313/1000000)⟩, ⟨567, true, (47487/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨478, true, (27623/200000)⟩, ⟨27, true, (123259/1000000)⟩, ⟨126, true, (5593/50000)⟩, ⟨579, true, (228991/1000000)⟩, ⟨368, true, (115451/1000000)⟩, ⟨16, true, (13731/100000)⟩, ⟨679, true, (176313/1000000)⟩, ⟨567, true, (47487/250000)⟩, ⟨267, true, (17763/100000)⟩, ⟨246, true, (269269/1000000)⟩, ⟨13, true, (451763/1000000)⟩, ⟨259, true, (259501/500000)⟩, ⟨239, true, (259357/500000)⟩, ⟨234, true, (216791/500000)⟩, ⟨59, true, (429931/1000000)⟩, ⟨278, true, (213163/1000000)⟩, ⟨469, true, (134337/500000)⟩, ⟨479, true, (13267/62500)⟩, ⟨578, true, (103481/1000000)⟩, ⟨379, true, (172369/1000000)⟩, ⟨369, true, (7633/40000)⟩, ⟨236, true, (234889/1000000)⟩, ⟨347, true, (7093/62500)⟩, ⟨138, true, (83041/500000)⟩, ⟨356, true, (457011/1000000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨358, true, (51281/500000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨489, false, (42499659733/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 21, 25, 28, 29, 30, 31, 32, 34, 36, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 114, 116] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [31, 48, 17, 0, 13, 66, 12], ⟨237, true, (113557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [32, 49, 18, 1, 60, 24, 29], ⟨137, true, (249011/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [32, 50, 5, 20, 26, 6, 22], ⟨367, true, (174101/1000000)⟩⟩, ⟨.polynomial 0, [2, 67, 25], ⟨234, true, (216801/500000)⟩⟩, ⟨.polynomial 1, [25, 6, 58], ⟨123, true, (439749/1000000)⟩⟩, ⟨.polynomial 81, [69, 20, 5], ⟨248, true, (222139/500000)⟩⟩, ⟨.polynomial 61, [15, 67, 22], ⟨249, true, (630943/1000000)⟩⟩, ⟨.polynomial 3, [15, 68, 13], ⟨279, true, (446943/1000000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (446943/1000000)⟩, ⟨249, true, (630943/1000000)⟩, ⟨248, true, (222139/500000)⟩, ⟨123, true, (439749/1000000)⟩, ⟨234, true, (216801/500000)⟩, ⟨367, true, (174101/1000000)⟩, ⟨137, true, (249011/1000000)⟩, ⟨237, true, (113557/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 63, [63, 5, 15], ⟨356, true, (457049/1000000)⟩⟩, ⟨.polynomial 7, [4, 66, 75, 68, 52], ⟨138, true, (166087/1000000)⟩⟩, ⟨.polynomial 78, [76, 29, 22, 63, 50], ⟨389, true, (154101/1000000)⟩⟩, ⟨.polynomial 65, [71, 9, 70, 66, 43], ⟨347, true, (11349/100000)⟩⟩, ⟨.polynomial 20, [32, 83, 73, 80, 24, 79, 56], ⟨236, true, (234899/1000000)⟩⟩, ⟨.polynomial 22, [67, 27, 62, 81, 41, 80, 59], ⟨369, true, (19083/100000)⟩⟩, ⟨.polynomial 69, [67, 28, 62, 82, 3, 39, 59], ⟨379, true, (172377/1000000)⟩⟩, ⟨.polynomial 82, [70, 9, 68, 80, 44, 79, 58], ⟨578, true, (51743/500000)⟩⟩]
def state54 : List Endpoint := [⟨578, true, (51743/500000)⟩, ⟨379, true, (172377/1000000)⟩, ⟨369, true, (19083/100000)⟩, ⟨236, true, (234899/1000000)⟩, ⟨347, true, (11349/100000)⟩, ⟨389, true, (154101/1000000)⟩, ⟨138, true, (166087/1000000)⟩, ⟨356, true, (457049/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 27, [75, 77, 70, 9, 74, 78, 55], ⟨146, true, (57587/250000)⟩⟩, ⟨.polynomial 70, [73, 78, 71, 28, 8, 79, 56], ⟨156, true, (221467/1000000)⟩⟩, ⟨.polynomial 35, [89, 72, 85, 13, 88, 74, 65], ⟨256, true, (971/5000)⟩⟩, ⟨.polynomial 71, [89, 47, 80, 29, 88, 73, 60], ⟨69, true, (105131/1000000)⟩⟩, ⟨.polynomial 72, [85, 18, 72, 15, 84, 76, 54], ⟨257, true, (3567/20000)⟩⟩, ⟨.polynomial 37, [2, 49, 82, 77, 32, 75, 62], ⟨569, true, (231811/1000000)⟩⟩, ⟨.polynomial 79, [18, 70, 15, 75, 34, 22, 55], ⟨278, true, (26647/125000)⟩⟩, ⟨.polynomial 75, [90, 28, 5], ⟨15, true, (451777/1000000)⟩⟩]
def state55 : List Endpoint := [⟨15, true, (451777/1000000)⟩, ⟨278, true, (26647/125000)⟩, ⟨569, true, (231811/1000000)⟩, ⟨257, true, (3567/20000)⟩, ⟨69, true, (105131/1000000)⟩, ⟨256, true, (971/5000)⟩, ⟨156, true, (221467/1000000)⟩, ⟨146, true, (57587/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨15, true, (451777/1000000)⟩, ⟨278, true, (26647/125000)⟩, ⟨569, true, (231811/1000000)⟩, ⟨257, true, (3567/20000)⟩, ⟨69, true, (105131/1000000)⟩, ⟨256, true, (971/5000)⟩, ⟨146, true, (57587/250000)⟩, ⟨578, true, (51743/500000)⟩, ⟨379, true, (172377/1000000)⟩, ⟨369, true, (19083/100000)⟩, ⟨236, true, (234899/1000000)⟩, ⟨347, true, (11349/100000)⟩, ⟨138, true, (166087/1000000)⟩, ⟨356, true, (457049/1000000)⟩, ⟨279, true, (446943/1000000)⟩, ⟨249, true, (630943/1000000)⟩, ⟨237, true, (113557/500000)⟩, ⟨478, true, (27623/200000)⟩, ⟨27, true, (123259/1000000)⟩, ⟨126, true, (5593/50000)⟩, ⟨579, true, (228991/1000000)⟩, ⟨246, true, (269269/1000000)⟩, ⟨469, true, (134337/500000)⟩, ⟨57, true, (275049/1000000)⟩, ⟨179, true, (121999/1000000)⟩, ⟨456, true, (134119/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨589, false, (42499659733/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 23, 24, 25, 26, 27, 33, 40, 49, 50, 51, 52, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 52, [55, 4, 2], ⟨59, true, (214971/500000)⟩⟩, ⟨.polynomial 54, [11, 51, 10], ⟨239, true, (518729/1000000)⟩⟩, ⟨.polynomial 56, [7, 52, 4], ⟨259, true, (519011/1000000)⟩⟩, ⟨.polynomial 58, [10, 23, 42], ⟨589, true, (425477/1000000)⟩⟩, ⟨.polynomial 77, [4], ⟨13, true, (451777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,7, false⟩, [42, 7, 9, 60, 23, 8, 19], ⟨267, true, (35529/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [42, 17, 59, 22, 11, 19, 31], ⟨567, true, (94977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 52, 26, 17, 21, 15, 31], ⟨679, true, (7053/40000)⟩⟩]
def state56 : List Endpoint := [⟨679, true, (7053/40000)⟩, ⟨567, true, (94977/500000)⟩, ⟨267, true, (35529/200000)⟩, ⟨13, true, (451777/1000000)⟩, ⟨589, true, (425477/1000000)⟩, ⟨259, true, (519011/1000000)⟩, ⟨239, true, (518729/1000000)⟩, ⟨59, true, (214971/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [38, 14, 27, 29, 62, 56, 20], ⟨368, true, (115453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [38, 26, 10, 62, 6, 51, 5], ⟨579, true, (229/1000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [37, 49, 0, 17, 23, 1, 19], ⟨367, true, (174109/1000000)⟩⟩, ⟨.polynomial 3, [5, 61, 3], ⟨279, true, (44697/100000)⟩⟩, ⟨.polynomial 63, [58, 1, 5], ⟨356, true, (457063/1000000)⟩⟩, ⟨.polynomial 64, [59, 21, 3], ⟨359, true, (494377/1000000)⟩⟩, ⟨.polynomial 78, [68, 22, 12, 58, 47], ⟨389, true, (77053/500000)⟩⟩, ⟨.polynomial 69, [59, 14, 54, 71, 0, 38, 53], ⟨379, true, (8619/50000)⟩⟩]
def state57 : List Endpoint := [⟨379, true, (8619/50000)⟩, ⟨389, true, (77053/500000)⟩, ⟨359, true, (494377/1000000)⟩, ⟨356, true, (457063/1000000)⟩, ⟨279, true, (44697/100000)⟩, ⟨367, true, (174109/1000000)⟩, ⟨579, true, (229/1000)⟩, ⟨368, true, (115453/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨379, true, (8619/50000)⟩, ⟨359, true, (494377/1000000)⟩, ⟨356, true, (457063/1000000)⟩, ⟨279, true, (44697/100000)⟩, ⟨579, true, (229/1000)⟩, ⟨13, true, (451777/1000000)⟩, ⟨259, true, (519011/1000000)⟩, ⟨347, true, (11349/100000)⟩, ⟨249, true, (630943/1000000)⟩, ⟨126, true, (5593/50000)⟩, ⟨246, true, (269269/1000000)⟩, ⟨469, true, (134337/500000)⟩, ⟨139, true, (46353/250000)⟩, ⟨249, false, (220/251)⟩, ⟨245, false, (5314261665817981/12600200000000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 2, 3, 4, 6, 11, 13, 27, 31, 35, 37, 38, 42, 44, 47, 48, 50, 51, 55, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 71, 73, 74] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 70, [25, 27, 23, 6, 2, 28, 15], ⟨156, true, (221471/1000000)⟩⟩, ⟨.polynomial 32, [31, 2, 4, 27, 9, 25, 18], ⟨479, true, (106149/500000)⟩⟩, ⟨.polynomial 71, [35, 14, 29, 7, 34, 25, 18], ⟨69, true, (105133/1000000)⟩⟩, ⟨.polynomial 84, [10, 3, 1], ⟨349, true, (62271/125000)⟩⟩, ⟨.polynomial 85, [28, 4, 8], ⟨359, true, (24719/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,9, true⟩, [18, 16, 32, 15, 20, 1], ⟨369, false, (388909/1000000)⟩⟩]
def state58 : List Endpoint := [⟨369, false, (388909/1000000)⟩, ⟨359, true, (24719/50000)⟩, ⟨349, true, (62271/125000)⟩, ⟨69, true, (105133/1000000)⟩, ⟨479, true, (106149/500000)⟩, ⟨156, true, (221471/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4]),(-1,[3])]
def factor3 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-105133/1000000),[])]
def factor6 : Polynomial := [(-1,[2, 13]), (1,[1, 13]), ((189/251),[])]
def factor7 : Polynomial := [((-7285938334182019/12600200000000000),[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])]
def factor8 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-36284533687099/62750000000000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-5593/50000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-24719/50000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((388909/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor18 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-221471/1000000),[])]
def factor19 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
namespace CoordinateRelation22
def terms : SignedPoly := [(0,[]), (1,[(8,4,5)]), (-1,[(3,8,4)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[10]), (1,[]), (-1,[2, 11]), (1,[2, 3])]
namespace CoordinateRelation23
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation23
def factor23 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 5]), (-1,[2, 3]), (-1,[4, 5]), (1,[3, 4])]
def factor25 : Polynomial := [((502000000/58948109),[11]), ((-62000000/58948109),[])]
def factor26 : Polynomial := [((50200000/11759803),[1]), ((-6200000/11759803),[])]
def factor27 : Polynomial := [((125500000/17266293),[2]), ((-8430337/1569663),[])]
def factor28 : Polynomial := [((-50200000/11759803),[1]), ((17959803/11759803),[])]
def factor29 : Polynomial := [((125500000/17266293),[4]), ((-8430337/1569663),[])]
def factor30 : Polynomial := [((125500000/17266293),[5]), ((-8430337/1569663),[])]
def factor31 : Polynomial := [((500000/98571),[9]), ((-356743/197142),[])]
def factor32 : Polynomial := [((1000000/118193),[10]), ((-881807/118193),[])]
def factor33 : Polynomial := [((-251000000/58727731),[12]), ((89727731/58727731),[])]
def factor34 : Polynomial := [((-100000/10777),[6]), ((64855/21554),[])]
def factor35 : Polynomial := [((-502000000/58948109),[11]), ((120948109/58948109),[])]
def factor36 : Polynomial := [((1000000/118193),[13]), ((-881807/118193),[])]
def factor37 : Polynomial := [((251000000/35923879),[0]), ((-31000000/35923879),[])]
def factor38 : Polynomial := [((100000/10777),[6]), ((-43301/21554),[])]
def factor39 : Polynomial := [((251000000/58727731),[12]), ((-31000000/58727731),[])]
def factor40 : Polynomial := [((-1000000/118193),[13]), ((1000000/118193),[])]
def factor41 : Polynomial := [((-1000000/118193),[10]), ((1000000/118193),[])]
def factor42 : Polynomial := [((-125500000/17266293),[2]), ((10000000/1569663),[])]
def factor43 : Polynomial := [((-251000000/35923879),[0]), ((66923879/35923879),[])]
def factor44 : Polynomial := [((100400000/13812983),[3]), ((-74187017/13812983),[])]
def factor45 : Polynomial := [((-500000/98571),[9]), ((553885/197142),[])]
def factor46 : Polynomial := [((-125500000/17266293),[4]), ((10000000/1569663),[])]
def factor47 : Polynomial := [((-100400000/13812983),[3]), ((88000000/13812983),[])]
def factor48 : Polynomial := [((-125500000/17266293),[5]), ((10000000/1569663),[])]
def factor49 : Polynomial := [((-100000/10777),[7]), ((110777/21554),[])]
def factor50 : Polynomial := [((100000/10777),[7]), ((-89223/21554),[])]
def factor51 : Polynomial := [((-500000/98571),[8]), ((261165/65714),[])]
def factor52 : Polynomial := [((500000/98571),[8]), ((-195451/65714),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52], [(101,[0, 25]), (167,[1, 26]), (142,[1, 27]), (12,[1, 25]), (796,[2]), (615,[2, 28]), (59,[2, 27]), (9,[2, 29]), (72,[2, 30]), (205,[2, 31]), (101,[2, 32]), (36,[2, 25]), (234,[2, 33]), (3171,[3]), (36,[3, 26]), (171,[3, 27]), (153,[3, 29]), (11,[3, 34]), (215,[3, 35]), (396,[3, 33]), (161,[3, 36]), (183,[4, 37]), (750,[4, 28]), (61,[4, 27]), (5,[4, 38]), (39,[4, 25]), (505,[4, 39]), (28,[5, 40]), (114,[6, 41]), (79,[7, 41]), (2956,[8]), (344,[8, 26]), (426,[8, 42]), (41,[8, 30]), (158,[8, 31]), (88,[8, 32]), (75,[8, 25]), (354,[8, 33]), (78,[9, 40]), (4,[10, 40]), (379,[11, 43]), (36,[11, 28]), (38,[11, 42]), (230,[11, 30]), (11,[11, 38]), (91,[11, 25]), (33,[11, 33]), (228,[12]), (59,[12, 42]), (855,[12, 44]), (407,[12, 31]), (65,[12, 32]), (1399,[12, 35]), (63,[12, 33]), (149,[12, 36]), (28,[13, 41]), (321,[14]), (196,[14, 37]), (635,[14, 26]), (120,[14, 42]), (107,[14, 29]), (5,[14, 38]), (22,[14, 25]), (532,[14, 33]), (34,[14, 36]), (3,[15, 41]), (10000,[16]), (725,[16, 28]), (59,[16, 27]), (355,[16, 44]), (291,[16, 30]), (407,[16, 45]), (200,[16, 35]), (248,[16, 33]), (201,[16, 36]), (2627,[17]), (59,[17, 27]), (407,[17, 45]), (93,[18, 41]), (35,[19, 37]), (73,[19, 46]), (277,[19, 34]), (49,[19, 25]), (1532,[20]), (90,[20, 43]), (393,[20, 28]), (351,[20, 27]), (297,[20, 29]), (11,[20, 34]), (188,[20, 32]), (91,[20, 35]), (33,[20, 39]), (28,[20, 36]), (1226,[21]), (393,[21, 28]), (318,[21, 27]), (158,[21, 31]), (200,[21, 25]), (248,[21, 39]), (42,[22]), (532,[22, 28]), (59,[22, 27]), (2277,[22, 31]), (200,[22, 35]), (204,[23]), (193,[23, 37]), (635,[23, 28]), (61,[23, 27]), (298,[23, 47]), (26,[23, 48]), (83,[23, 34]), (270,[23, 35]), (169,[23, 39]), (28,[23, 36]), (310,[24, 37]), (59,[24, 27]), (26,[24, 30]), (544,[24, 31]), (3,[37, 37, 34]), (7,[37, 26, 42]), (7,[37, 26, 35]), (13,[37, 26, 33]), (3,[37, 26, 40]), (2,[43, 28, 40]), (1,[37, 42, 42]), (14,[37, 27, 48]), (5,[37, 42, 38]), (3,[37, 42, 49]), (5,[37, 42, 25]), (1,[43, 27, 40]), (11,[37, 46, 48]), (1,[37, 46, 38]), (3,[37, 46, 50]), (1,[37, 29, 40]), (2,[37, 48, 34]), (2,[43, 48, 39]), (2,[37, 34, 39]), (3,[43, 38, 40]), (12,[37, 49, 39]), (1,[37, 33, 40]), (16,[26, 26, 45]), (1,[26, 26, 40]), (4,[26, 42, 44]), (6,[26, 42, 49]), (1,[26, 27, 40]), (10,[26, 44, 46]), (1,[26, 47, 48]), (9,[26, 44, 51]), (5,[26, 47, 45]), (11,[26, 47, 39]), (9,[26, 29, 48]), (7,[26, 46, 49]), (4,[26, 48, 34]), (6,[26, 48, 50]), (2,[26, 30, 45]), (7,[28, 48, 39]), (4,[26, 48, 40]), (6,[28, 38, 40]), (3,[26, 50, 40]), (1,[28, 49, 40]), (26,[26, 51, 25]), (9,[28, 52, 40]), (7,[26, 31, 45]), (22,[26, 45, 41]), (3,[26, 45, 25]), (2,[26, 45, 39]), (2,[28, 41, 40]), (3,[26, 35, 40]), (1,[28, 33, 40]), (2,[42, 42, 49]), (1,[27, 47, 46]), (6,[27, 47, 48]), (10,[42, 44, 51]), (2,[27, 47, 25]), (3,[27, 46, 48]), (1,[42, 46, 50]), (1,[42, 29, 25]), (5,[27, 48, 34]), (2,[42, 48, 45]), (9,[27, 48, 39]), (1,[42, 48, 40]), (4,[27, 38, 40]), (1,[27, 49, 40]), (9,[42, 51, 25]), (7,[27, 52, 40]), (7,[42, 45, 41]), (6,[42, 45, 39]), (7,[27, 45, 40]), (3,[42, 31, 40]), (2,[27, 41, 40]), (2,[42, 25, 25]), (5,[42, 25, 39]), (3,[42, 35, 40]), (6,[47, 46, 48]), (2,[47, 46, 31]), (1,[47, 29, 41]), (4,[47, 29, 25]), (1,[47, 48, 51]), (7,[47, 51, 31]), (2,[44, 52, 41]), (6,[47, 51, 25]), (10,[47, 51, 39]), (8,[44, 31, 41]), (1,[46, 46, 48]), (1,[29, 46, 40]), (1,[46, 48, 34]), (10,[46, 48, 31]), (2,[46, 30, 41]), (4,[46, 48, 35]), (4,[29, 48, 39]), (2,[29, 48, 40]), (1,[29, 34, 40]), (1,[29, 50, 41]), (1,[46, 50, 25]), (2,[29, 31, 41]), (1,[46, 45, 25]), (2,[46, 45, 39]), (4,[29, 31, 40]), (1,[29, 25, 40]), (1,[30, 34, 41]), (1,[48, 38, 25]), (2,[48, 34, 39]), (2,[30, 38, 40]), (6,[48, 49, 39]), (7,[48, 51, 25]), (7,[30, 31, 41]), (6,[48, 32, 39]), (1,[48, 35, 39]), (1,[48, 39, 39]), (1,[48, 33, 40]), (2,[38, 41, 36]), (5,[50, 41, 33]), (6,[51, 45, 35]), (4,[52, 31, 40]), (6,[51, 33, 40]), (6,[31, 45, 41]), (2,[45, 41, 40]), (3,[41, 25, 40]), (3,[41, 33, 36]), (5,[25, 25, 33]), (7,[35, 39, 39])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage0.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state58, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage0.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (105133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((105133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, false, (189/251)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,9)) ≤ (((189/251):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, false, (5314261665817981/12600200000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,5)) ≤ (((5314261665817981/12600200000000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (36284533687099/62750000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((36284533687099/62750000000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (5593/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((5593/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (24719/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((24719/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨369, false, (388909/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,6,9)) ≤ (((388909/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (221471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((221471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation22.terms (by
      have hcap := p.radial_depth.1
      have hside := (p.square 2).2.1
      norm_num [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [hcap,hside]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation23.terms (by simpa [CoordinateRelation23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation24.terms (by
      have h := p.upper_area.1
      norm_num [CoordinateRelation24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (369457/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (71553/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (369457/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (369457/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (356743/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (881807/1000000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (357481/1000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (12971/40000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (120948109/502000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (881807/1000000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (43301/200000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (266629/1000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (74187017/100400000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (110777/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (89223/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (156699/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (586353/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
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
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  exact weighted_false p hbox hs hstate58


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(74187017/100400000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(120948109/502000000),true⟩)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hBEQ : OrientHolds false (Bracket.eval W (2,4,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmpmmpppmmh.bounds_hold p hc hcut0 hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS
  exact Stage1.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmmhl
