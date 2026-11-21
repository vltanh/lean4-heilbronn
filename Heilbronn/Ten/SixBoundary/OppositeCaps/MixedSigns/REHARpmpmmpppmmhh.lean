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

/-! The scalar contradiction of the HA/RE route Rpmpmmpppmmhh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmmhh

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

def splitBox : Box := [((31/251),(266629/1000000)), ((31/251),(71553/200000)), ((369457/500000),(220/251)), ((74187017/100400000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((117251/200000),(156699/200000)), ((71329/200000),(110777/200000)), ((881807/1000000),1), ((120948109/502000000),(358359/1000000)), ((31/251),(357519/1000000)), ((881807/1000000),1)]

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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-12140961657907/50200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-851674677531/25100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-164898046647/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-15013174416219/502000000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-841810132581/502000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-15119715598693983/126002000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨145, false, (65532491049551/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨236, false, (20936853/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨78, false, (36298329271641/100400000000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (198221208493187/251000000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨36, false, (1051548539/2520040000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (61716589993187/125500000000000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (191038836624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (3412580250109977/25200400000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (76279/200000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (116002956494801/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (12140961657907/50200000000000)⟩, ⟨267, true, (478086376569/5020000000000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨128, true, (237656429351161/502000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (16975169443277/50200000000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨249, true, (2843875639907/5020000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (34007257227/200000000000)⟩, ⟨89, true, (63709131097/125000000000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (83292843799/200000000000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨58, true, (142139012030647/251000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (99682056296201/251000000000000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨36, true, (190351229849/1000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨34, true, (29027645939769/50200000000000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨27, true, (63757049/630010000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (14771625373/25200400000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((14771625373/25200400000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,6,9) false (20936853/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((20936853/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (686675284/984390625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((686675284/984390625))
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
    cap_seed hs (4,8,9) false (36015367743/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((36015367743/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (319051891/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((319051891/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (65532491049551/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((65532491049551/251000000000000))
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
    cap_seed hs (3,4,6) true (8150874617/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((8150874617/12600200000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (45878729187289937/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((45878729187289937/63001000000000000))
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
    cap_seed hs (2,4,8) false (3509570801/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((3509570801/6300100000))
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
    cap_seed hs (0,7,8) false (36298329271641/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((36298329271641/100400000000000))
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
    cap_seed hs (0,5,8) false (198221208493187/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((198221208493187/251000000000000))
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
    cap_seed hs (0,4,8) false (319051891/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((319051891/502000000))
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
    cap_seed hs (0,3,9) true (51181855339/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51181855339/63001000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (61716589993187/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-61716589993187/125500000000000))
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
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,1,8) true (191038836624399/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-191038836624399/502000000000000))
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
    floor_seed hs (3,6,8) false (3412580250109977/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 6 8 true
              [(1,[6, 11]), (-1,[2, 11]), (-1,[7, 10]), (1,[2, 7])] ((-3412580250109977/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,8,9) true (116002956494801/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-116002956494801/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,6,8) false (12140961657907/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
              [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-12140961657907/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,1,8) false (237656429351161/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-237656429351161/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (16975169443277/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-16975169443277/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,3,6) true (34007257227/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-34007257227/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (63709131097/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-63709131097/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,8) false (83292843799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 true
              [(-1,[5, 10]), (1,[0, 10])] ((-83292843799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,1,6) false (4090082557/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-4090082557/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (142139012030647/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-142139012030647/251000000000000))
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
    floor_seed hs (0,3,8) true (49114808506813/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-49114808506813/251000000000000))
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
    floor_seed hs (0,2,8) true (15550071913/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-15550071913/126002000000))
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
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(-1,[34, 56]), (1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,2,3,7⟩
def clause : Clause := [[(-1,[24, 347]), (-1,[34, 247]), (1,[47, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(1,[234, 147]), (-1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,5,6,8,9⟩
def clause : Clause := [[(1,[156, 189]), (-1,[158, 169]), (-1,[159, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,3,7,9⟩
def clause : Clause := [[(-1,[38, 789]), (1,[78, 389]), (-1,[89, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,5,7,9⟩
def clause : Clause := [[(-1,[58, 789]), (1,[78, 589]), (-1,[89, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,5,1,7,9⟩
def clause : Clause := [[(-1,[158, 789]), (-1,[578, 189]), (1,[589, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(-1,[136, 49]), (-1,[169, 34]), (1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 3 1 7 8
def clause : Clause := [[(1,[137, 48]), (-1,[178, 34]), (-1,[378, 14]), (-1,[138, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 4 3 7 8 9
def clause : Clause := [[(-1,[378, 49]), (-1,[789, 34]), (-1,[389, 47]), (1,[379, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 5 2 3 6 9
def clause : Clause := [[(1,[236, 59]), (-1,[369, 25]), (-1,[269, 35]), (-1,[239, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 8 2 4 1 7
def clause : Clause := [[(-1,[124, 78]), (-1,[147, 28]), (1,[127, 48]), (-1,[247, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(-1,[246, 78]), (-1,[467, 28]), (1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (1,[157, 234]), (-1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 4 3 5 7 9
def clause : Clause := [[(-1,[357, 249]), (1,[579, 234]), (-1,[379, 245]), (-1,[359, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 4 3 1 7 8
def clause : Clause := [[(1,[137, 248]), (-1,[178, 234]), (-1,[378, 124]), (-1,[138, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 9 0 3 5 6
def clause : Clause := [[(-1,[35, 269]), (-1,[356, 29]), (-1,[56, 239]), (1,[36, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 5 0 2 4 7
def clause : Clause := [[(-1,[24, 357]), (-1,[247, 35]), (1,[47, 235]), (-1,[27, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 5 0 7 8 9
def clause : Clause := [[(1,[78, 359]), (-1,[789, 35]), (-1,[89, 357]), (-1,[79, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (1,[147, 235]), (-1,[127, 345]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 5 2 4 7 9
def clause : Clause := [[(-1,[247, 359]), (1,[479, 235]), (-1,[279, 345]), (-1,[249, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (1,[256, 13]), (-1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (1,[57, 134]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (-1,[478, 136]), (1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 8 3 5 1 7
def clause : Clause := [[(1,[135, 478]), (-1,[157, 348]), (-1,[137, 458]), (-1,[357, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (1,[679, 135]), (-1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 7 0 3 5 8
def clause : Clause := [[(-1,[35, 178]), (-1,[358, 17]), (1,[58, 137]), (-1,[38, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 1 8 2 4 5 7
def clause : Clause := [[(-1,[245, 178]), (-1,[457, 128]), (1,[257, 148]), (-1,[247, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 1 8 3 4 5 7
def clause : Clause := [[(-1,[345, 178]), (-1,[457, 138]), (-1,[357, 148]), (1,[347, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 9 0 2 4 1
def clause : Clause := [[(-1,[24, 169]), (1,[124, 69]), (-1,[14, 269]), (-1,[12, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 8 9 0 3 5 7
def clause : Clause := [[(-1,[35, 789]), (-1,[357, 89]), (-1,[57, 389]), (1,[37, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 8 9 2 3 5 7
def clause : Clause := [[(-1,[235, 789]), (-1,[357, 289]), (-1,[257, 389]), (1,[237, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(-1,[124]), (1,[127]), (-1,[247]), (1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,7,8)
def clause : Clause := [[(-1,[247]), (-1,[278]), (1,[248]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,4,8) 7
def clause : Clause := [[(1,[248]), (-1,[247]), (-1,[478]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(1,[245, 147]), (-1,[124, 457]), (-1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (-1,[247, 148]), (1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (1,[248, 479]), (-1,[249, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨8,0,3,4,9⟩
def clause : Clause := [[(-1,[38, 489]), (1,[48, 389]), (-1,[89, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 4 3 7 8 9
def clause : Clause := [[(-1,[378, 249]), (-1,[789, 234]), (-1,[389, 247]), (1,[379, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (1,[257, 134]), (-1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 7 4 5 1 8
def clause : Clause := [[(-1,[145, 378]), (1,[158, 347]), (-1,[148, 357]), (-1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 7 8 0 3 5 9
def clause : Clause := [[(-1,[35, 789]), (1,[359, 78]), (-1,[59, 378]), (-1,[39, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (2,4,1,8)
def clause : Clause := [[(-1,[124]), (1,[128]), (-1,[248]), (1,[148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C100

namespace C101
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(-1,[247, 157]), (1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,6,7,8⟩
def clause : Clause := [[(-1,[246, 478]), (-1,[247, 468]), (1,[248, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (1,[125, 36]), (-1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 1 6 0 3 5 9
def clause : Clause := [[(-1,[35, 169]), (-1,[359, 16]), (-1,[59, 136]), (1,[39, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 7 9 0 3 4 8
def clause : Clause := [[(-1,[34, 789]), (-1,[348, 79]), (1,[48, 379]), (-1,[38, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 8 9 3 4 5 7
def clause : Clause := [[(-1,[345, 789]), (-1,[457, 389]), (-1,[357, 489]), (1,[347, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨9,5,1,6,8⟩
def clause : Clause := [[(-1,[159, 689]), (1,[569, 189]), (-1,[589, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 4 7 0 2 3 5
def clause : Clause := [[(-1,[23, 457]), (1,[235, 47]), (-1,[35, 247]), (-1,[25, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 8 9 2 4 5 7
def clause : Clause := [[(-1,[245, 789]), (-1,[457, 289]), (1,[257, 489]), (-1,[247, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 7 2 5 8 9
def clause : Clause := [[(1,[258, 479]), (-1,[589, 247]), (-1,[289, 457]), (-1,[259, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    signed_clause hs C72.terms (by
      have h := p.upper_area.2
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    signed_clause hs C100.terms (by simpa [C100.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C101.terms (by simpa [C101.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [93, 85, 54], ⟨13, true, (385603/1000000)⟩⟩, ⟨.polynomial 1, [86, 83, 40], ⟨17, true, (72063/250000)⟩⟩, ⟨.polynomial 2, [81, 72, 56], ⟨123, true, (89009/250000)⟩⟩, ⟨.polynomial 3, [82, 68, 55], ⟨239, true, (89009/250000)⟩⟩, ⟨.polynomial 4, [71, 69, 39], ⟨279, true, (70309/250000)⟩⟩, ⟨.polynomial 5, [10, 49, 42], ⟨147, false, (224781/500000)⟩⟩, ⟨.polynomial 6, [8, 46, 43], ⟨157, false, (127891/250000)⟩⟩, ⟨.polynomial 7, [102, 94, 100, 97, 39], ⟨46, true, (52267/500000)⟩⟩]
def state0 : List Endpoint := [⟨46, true, (52267/500000)⟩, ⟨157, false, (127891/250000)⟩, ⟨147, false, (224781/500000)⟩, ⟨279, true, (70309/250000)⟩, ⟨239, true, (89009/250000)⟩, ⟨123, true, (89009/250000)⟩, ⟨17, true, (72063/250000)⟩, ⟨13, true, (385603/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 73, 83, 76, 23], ⟨126, true, (52561/500000)⟩⟩, ⟨.polynomial 9, [103, 68, 101, 72, 42], ⟨358, true, (115937/1000000)⟩⟩, ⟨.polynomial 10, [9, 69, 102, 72, 43], ⟨138, true, (225231/1000000)⟩⟩, ⟨.polynomial 11, [113, 71, 106, 85, 33], ⟨47, true, (54797/500000)⟩⟩, ⟨.polynomial 12, [88, 72, 86, 74, 34], ⟨147, true, (104121/500000)⟩⟩, ⟨.polynomial 13, [75, 61, 72, 63, 18], ⟨345, true, (25239/200000)⟩⟩, ⟨.polynomial 14, [86, 68, 5, 72, 34], ⟨156, true, (199173/1000000)⟩⟩, ⟨.polynomial 15, [91, 56, 83, 65, 29], ⟨149, true, (101141/1000000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨345, true, (25239/200000)⟩, ⟨147, true, (104121/500000)⟩, ⟨47, true, (54797/500000)⟩, ⟨138, true, (225231/1000000)⟩, ⟨358, true, (115937/1000000)⟩, ⟨126, true, (52561/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 58, 5, 1, 24], ⟨168, true, (103359/1000000)⟩⟩, ⟨.polynomial 17, [75, 55, 71, 58, 20], ⟨139, true, (46353/250000)⟩⟩, ⟨.polynomial 18, [60, 56, 59, 1, 21], ⟨189, true, (66319/500000)⟩⟩, ⟨.polynomial 19, [111, 53, 99, 70, 42], ⟨389, true, (567/3125)⟩⟩, ⟨.polynomial 20, [106, 54, 100, 60, 20], ⟨78, true, (17071/100000)⟩⟩, ⟨.polynomial 21, [63, 55, 61, 2, 21], ⟨178, true, (49533/500000)⟩⟩, ⟨.polynomial 22, [76, 110, 60, 117, 4, 14, 50], ⟨369, true, (146207/1000000)⟩⟩, ⟨.polynomial 23, [1, 118, 74, 112, 12, 11, 50], ⟨137, true, (198077/1000000)⟩⟩]
def state2 : List Endpoint := [⟨137, true, (198077/1000000)⟩, ⟨369, true, (146207/1000000)⟩, ⟨178, true, (49533/500000)⟩, ⟨78, true, (17071/100000)⟩, ⟨389, true, (567/3125)⟩, ⟨189, true, (66319/500000)⟩, ⟨139, true, (46353/250000)⟩, ⟨168, true, (103359/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [75, 112, 58, 119, 4, 12, 51], ⟨379, true, (174011/1000000)⟩⟩, ⟨.polynomial 25, [2, 126, 90, 119, 21, 112, 49], ⟨236, true, (24811/125000)⟩⟩, ⟨.polynomial 25, [3, 127, 91, 120, 22, 113, 45], ⟨59, true, (157049/500000)⟩⟩, ⟨.polynomial 26, [81, 0, 65, 121, 9, 114, 53], ⟨369, true, (174507/1000000)⟩⟩, ⟨.polynomial 27, [70, 127, 97, 115, 99, 113, 42], ⟨68, true, (30609/200000)⟩⟩, ⟨.polynomial 28, [105, 8, 16, 126, 103, 113, 56], ⟨127, true, (149923/500000)⟩⟩, ⟨.polynomial 29, [105, 9, 75, 127, 104, 1, 57], ⟨267, true, (98213/1000000)⟩⟩, ⟨.polynomial 30, [89, 105, 7, 108, 87, 107, 24], ⟨234, true, (34129/100000)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (34129/100000)⟩, ⟨267, true, (98213/1000000)⟩, ⟨127, true, (149923/500000)⟩, ⟨68, true, (30609/200000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨59, true, (157049/500000)⟩, ⟨236, true, (24811/125000)⟩, ⟨379, true, (174011/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [88, 105, 7, 109, 87, 106, 54], ⟨579, true, (7321/40000)⟩⟩, ⟨.polynomial 32, [11, 1, 84, 109, 22, 107, 49], ⟨137, true, (221653/1000000)⟩⟩, ⟨.polynomial 33, [128, 99, 91, 130, 121, 30, 46], ⟨36, true, (97603/500000)⟩⟩, ⟨.polynomial 33, [129, 100, 92, 131, 122, 31, 65], ⟨259, true, (352257/1000000)⟩⟩, ⟨.polynomial 34, [98, 101, 90, 109, 97, 104, 54], ⟨146, true, (22239/100000)⟩⟩, ⟨.polynomial 35, [139, 93, 111, 131, 135, 23, 58], ⟨47, true, (132863/1000000)⟩⟩, ⟨.polynomial 36, [72, 132, 118, 94, 119, 28, 45], ⟨78, true, (197167/1000000)⟩⟩, ⟨.polynomial 36, [73, 133, 119, 95, 120, 29, 62], ⟨359, true, (410649/1000000)⟩⟩]
def state4 : List Endpoint := [⟨359, true, (410649/1000000)⟩, ⟨78, true, (197167/1000000)⟩, ⟨47, true, (132863/1000000)⟩, ⟨146, true, (22239/100000)⟩, ⟨259, true, (352257/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨137, true, (221653/1000000)⟩, ⟨579, true, (7321/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨359, true, (410649/1000000)⟩, ⟨78, true, (197167/1000000)⟩, ⟨47, true, (132863/1000000)⟩, ⟨146, true, (22239/100000)⟩, ⟨259, true, (352257/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨137, true, (221653/1000000)⟩, ⟨579, true, (7321/40000)⟩, ⟨234, true, (34129/100000)⟩, ⟨267, true, (98213/1000000)⟩, ⟨127, true, (149923/500000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨236, true, (24811/125000)⟩, ⟨389, true, (567/3125)⟩, ⟨189, true, (66319/500000)⟩, ⟨139, true, (46353/250000)⟩, ⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨345, true, (25239/200000)⟩, ⟨138, true, (225231/1000000)⟩, ⟨358, true, (115937/1000000)⟩, ⟨126, true, (52561/500000)⟩, ⟨147, false, (224781/500000)⟩, ⟨279, true, (70309/250000)⟩, ⟨123, true, (89009/250000)⟩, ⟨17, true, (72063/250000)⟩, ⟨13, true, (385603/1000000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨145, false, (65532491049551/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (198221208493187/251000000000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (61716589993187/125500000000000)⟩, ⟨157, true, (72445872859/250000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨148, true, (191038836624399/502000000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (3412580250109977/25200400000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨289, true, (116002956494801/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (12140961657907/50200000000000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨128, true, (237656429351161/502000000000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨249, true, (2843875639907/5020000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (8467503/39375625)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (63709131097/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨58, true, (142139012030647/251000000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨27, true, (63757049/630010000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 20, 21, 22, 24, 25, 26, 29, 30, 31, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 69, 71, 72, 73, 74, 76, 78, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 101, 102, 104, 105, 106, 108, 109, 112, 113, 114, 115, 116, 117, 118, 120, 123, 125, 126, 127, 129, 130, 131, 132, 134, 136, 137, 138, 139, 140, 141, 142, 143] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [87, 72, 10, 18, 85, 74, 47], ⟨147, true, (9311/40000)⟩⟩, ⟨.polynomial 37, [88, 73, 11, 19, 86, 75, 23], ⟨235, true, (97471/250000)⟩⟩, ⟨.polynomial 38, [87, 2, 25, 20, 86, 74, 49], ⟨479, true, (167819/1000000)⟩⟩, ⟨.polynomial 39, [60, 77, 17, 75, 61, 23, 37], ⟨178, true, (60981/500000)⟩⟩, ⟨.polynomial 40, [109, 75, 98, 28, 107, 78, 58], ⟨256, true, (45601/250000)⟩⟩, ⟨.polynomial 41, [101, 11, 72, 31, 7, 79, 43], ⟨57, true, (203203/1000000)⟩⟩, ⟨.polynomial 42, [92, 21, 85, 83, 90, 77, 52], ⟨469, true, (244361/1000000)⟩⟩, ⟨.polynomial 43, [2, 22, 86, 81, 11, 78, 53], ⟨569, true, (205001/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (205001/1000000)⟩, ⟨469, true, (244361/1000000)⟩, ⟨57, true, (203203/1000000)⟩, ⟨256, true, (45601/250000)⟩, ⟨178, true, (60981/500000)⟩, ⟨479, true, (167819/1000000)⟩, ⟨235, true, (97471/250000)⟩, ⟨147, true, (9311/40000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 44, [7, 78, 4, 84, 71, 79, 40], ⟨367, true, (2887/20000)⟩⟩, ⟨.polynomial 45, [78, 25, 66, 86, 22, 8, 41], ⟨379, true, (303/1600)⟩⟩, ⟨.polynomial 46, [72, 85, 16, 76, 82, 74, 45], ⟨478, true, (23661/250000)⟩⟩, ⟨.polynomial 47, [2, 71, 1, 28, 22, 73, 46], ⟨679, true, (29011/250000)⟩⟩, ⟨.polynomial 48, [76, 84, 31, 79, 87, 74, 50], ⟨578, true, (5939/62500)⟩⟩, ⟨.polynomial 49, [33, 105, 106, 84, 111, 30, 68], ⟨168, true, (29519/250000)⟩⟩, ⟨.polynomial 50, [113, 10, 34, 39, 112, 76, 64], ⟨137, true, (114117/500000)⟩⟩, ⟨.polynomial 51, [103, 11, 82, 97, 100, 76, 47], ⟨257, true, (177227/1000000)⟩⟩]
def state6 : List Endpoint := [⟨257, true, (177227/1000000)⟩, ⟨137, true, (114117/500000)⟩, ⟨168, true, (29519/250000)⟩, ⟨578, true, (5939/62500)⟩, ⟨679, true, (29011/250000)⟩, ⟨478, true, (23661/250000)⟩, ⟨379, true, (303/1600)⟩, ⟨367, true, (2887/20000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 52, [34, 12, 83, 35, 88, 80, 45], ⟨347, true, (25707/250000)⟩⟩, ⟨.polynomial 53, [123, 76, 112, 96, 121, 10, 61], ⟨69, true, (12151/125000)⟩⟩, ⟨.polynomial 54, [38, 0, 111, 29, 116, 10, 73], ⟨689, true, (17137/100000)⟩⟩, ⟨.polynomial 55, [27, 15, 106, 88, 43, 8, 57], ⟨278, true, (10271/62500)⟩⟩, ⟨.polynomial 56, [94, 77, 80, 89, 35, 7, 54], ⟨178, true, (63073/500000)⟩⟩, ⟨.polynomial 57, [120, 78, 93, 111, 15, 34, 48], ⟨37, true, (260997/1000000)⟩⟩, ⟨.polynomial 58, [20, 79, 94, 100, 6, 35, 49], ⟨237, true, (95021/500000)⟩⟩, ⟨.polynomial 59, [25, 24, 12], ⟨48, true, (212337/500000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (212337/500000)⟩, ⟨237, true, (95021/500000)⟩, ⟨37, true, (260997/1000000)⟩, ⟨178, true, (63073/500000)⟩, ⟨278, true, (10271/62500)⟩, ⟨689, true, (17137/100000)⟩, ⟨69, true, (12151/125000)⟩, ⟨347, true, (25707/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 60, [1, 8, 96], ⟨235, true, (460269/1000000)⟩⟩, ⟨.polynomial 61, [37, 104, 36], ⟨239, true, (93199/200000)⟩⟩, ⟨.polynomial 62, [113, 111, 48], ⟨127, true, (23897/62500)⟩⟩, ⟨.polynomial 63, [112, 7, 16], ⟨248, true, (17599/50000)⟩⟩, ⟨.polynomial 64, [23, 107, 20], ⟨259, true, (96081/200000)⟩⟩, ⟨.polynomial 65, [38, 108, 17], ⟨279, true, (307257/1000000)⟩⟩, ⟨.polynomial 66, [110, 109, 11], ⟨289, true, (506221/1000000)⟩⟩, ⟨.polynomial 67, [103, 21, 38], ⟨359, true, (2327/5000)⟩⟩]
def state8 : List Endpoint := [⟨359, true, (2327/5000)⟩, ⟨289, true, (506221/1000000)⟩, ⟨279, true, (307257/1000000)⟩, ⟨259, true, (96081/200000)⟩, ⟨248, true, (17599/50000)⟩, ⟨127, true, (23897/62500)⟩, ⟨239, true, (93199/200000)⟩, ⟨235, true, (460269/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 68, [31, 21, 11], ⟨148, true, (90713/200000)⟩⟩, ⟨.polynomial 69, [22, 30, 90], ⟨489, true, (355463/1000000)⟩⟩, ⟨.polynomial 70, [96, 21, 13], ⟨158, true, (510953/1000000)⟩⟩, ⟨.polynomial 71, [22, 42, 92], ⟨589, true, (371049/1000000)⟩⟩, ⟨.polynomial 72, [54], ⟨135, false, (174761/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [92, 109, 31, 15, 13, 112, 103], ⟨478, true, (2003/15625)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [92, 109, 130, 43, 134, 56, 106], ⟨456, true, (16817/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [93, 110, 131, 44, 40, 108, 18], ⟨678, true, (117481/1000000)⟩⟩]
def state9 : List Endpoint := [⟨678, true, (117481/1000000)⟩, ⟨456, true, (16817/125000)⟩, ⟨478, true, (2003/15625)⟩, ⟨135, false, (174761/200000)⟩, ⟨589, true, (371049/1000000)⟩, ⟨158, true, (510953/1000000)⟩, ⟨489, true, (355463/1000000)⟩, ⟨148, true, (90713/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨678, true, (117481/1000000)⟩, ⟨456, true, (16817/125000)⟩, ⟨478, true, (2003/15625)⟩, ⟨135, false, (174761/200000)⟩, ⟨589, true, (371049/1000000)⟩, ⟨158, true, (510953/1000000)⟩, ⟨489, true, (355463/1000000)⟩, ⟨148, true, (90713/200000)⟩, ⟨359, true, (2327/5000)⟩, ⟨289, true, (506221/1000000)⟩, ⟨279, true, (307257/1000000)⟩, ⟨259, true, (96081/200000)⟩, ⟨248, true, (17599/50000)⟩, ⟨127, true, (23897/62500)⟩, ⟨239, true, (93199/200000)⟩, ⟨235, true, (460269/1000000)⟩, ⟨237, true, (95021/500000)⟩, ⟨178, true, (63073/500000)⟩, ⟨278, true, (10271/62500)⟩, ⟨69, true, (12151/125000)⟩, ⟨347, true, (25707/250000)⟩, ⟨257, true, (177227/1000000)⟩, ⟨137, true, (114117/500000)⟩, ⟨168, true, (29519/250000)⟩, ⟨578, true, (5939/62500)⟩, ⟨379, true, (303/1600)⟩, ⟨367, true, (2887/20000)⟩, ⟨569, true, (205001/1000000)⟩, ⟨469, true, (244361/1000000)⟩, ⟨256, true, (45601/250000)⟩, ⟨78, true, (197167/1000000)⟩, ⟨146, true, (22239/100000)⟩, ⟨36, true, (97603/500000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨389, true, (567/3125)⟩, ⟨189, true, (66319/500000)⟩, ⟨139, true, (46353/250000)⟩, ⟨149, true, (101141/1000000)⟩, ⟨156, true, (199173/1000000)⟩, ⟨345, true, (25239/200000)⟩, ⟨138, true, (225231/1000000)⟩, ⟨358, true, (115937/1000000)⟩, ⟨126, true, (52561/500000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨145, false, (65532491049551/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (25215755083/31500500000)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (414639/1000000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (42454858383219/100400000000000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (12140961657907/50200000000000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨249, true, (2843875639907/5020000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨245, true, (2363446107/12600200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (63709131097/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (4090082557/40000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨14, true, (94457/200000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨27, true, (63757049/630010000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 41, 43, 45, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 123, 124, 125, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [67, 78, 96, 32, 94, 34, 35], ⟨689, true, (193327/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [65, 39, 97, 98, 110, 93, 92], ⟨246, true, (53773/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [66, 40, 98, 99, 107, 23, 15], ⟨267, true, (38149/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [67, 41, 99, 100, 104, 44, 43], ⟨368, true, (155401/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [67, 31, 23, 101, 114, 19, 18], ⟨236, true, (199653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [67, 25, 95, 21, 113, 107, 104], ⟨57, true, (137519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 5,6, false⟩, [68, 26, 96, 22, 35, 86, 7], ⟨567, true, (181463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 86, 28, 23, 94, 43, 79], ⟨179, true, (23343/200000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (23343/200000)⟩, ⟨567, true, (181463/1000000)⟩, ⟨57, true, (137519/500000)⟩, ⟨236, true, (199653/1000000)⟩, ⟨368, true, (155401/1000000)⟩, ⟨267, true, (38149/250000)⟩, ⟨246, true, (53773/200000)⟩, ⟨689, true, (193327/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [68, 86, 50, 3, 19, 16, 80], ⟨569, true, (25863/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [69, 87, 51, 4, 19, 34, 1], ⟨679, true, (155137/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [68, 12, 28, 100, 101, 17], ⟨147, true, (245759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [69, 13, 29, 101, 100, 17], ⟨479, true, (47427/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [70, 14, 30, 102, 100, 88, 17], ⟨157, true, (9151/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [71, 15, 31, 103, 24, 86, 17], ⟨579, true, (28571/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 42, 99, 12, 121, 112, 109], ⟨16, true, (133243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [72, 43, 100, 13, 106, 102], ⟨126, true, (111809/1000000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (28571/125000)⟩, ⟨157, true, (9151/31250)⟩, ⟨479, true, (47427/250000)⟩, ⟨147, true, (245759/1000000)⟩, ⟨679, true, (155137/1000000)⟩, ⟨569, true, (25863/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,5, true⟩, [73, 44, 101, 14, 77, 55, 66], ⟨356, false, (659703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [68, 5, 42, 37, 95, 48, 88], ⟨167, true, (12361/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 5, 40, 97, 100, 92, 25], ⟨478, true, (1051/8000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [2, 12, 45, 98, 55, 91, 90], ⟨179, true, (118419/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,8, false⟩, [67, 90, 8, 1, 32, 29], ⟨278, true, (43399/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [68, 91, 9, 2, 104, 17, 54], ⟨367, true, (101651/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [69, 92, 10, 3, 70, 59], ⟨147, false, (22679/62500)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 5,1, true⟩, [70, 93, 11, 4, 72, 68, 95], ⟨157, false, (111219/250000)⟩⟩]
def state12 : List Endpoint := [⟨157, false, (111219/250000)⟩, ⟨147, false, (22679/62500)⟩, ⟨367, true, (101651/500000)⟩, ⟨278, true, (43399/250000)⟩, ⟨179, true, (118419/1000000)⟩, ⟨478, true, (1051/8000)⟩, ⟨167, true, (12361/100000)⟩, ⟨356, false, (659703/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨157, false, (111219/250000)⟩, ⟨147, false, (22679/62500)⟩, ⟨367, true, (101651/500000)⟩, ⟨278, true, (43399/250000)⟩, ⟨179, true, (118419/1000000)⟩, ⟨478, true, (1051/8000)⟩, ⟨167, true, (12361/100000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (28571/125000)⟩, ⟨157, true, (9151/31250)⟩, ⟨479, true, (47427/250000)⟩, ⟨147, true, (245759/1000000)⟩, ⟨679, true, (155137/1000000)⟩, ⟨569, true, (25863/125000)⟩, ⟨567, true, (181463/1000000)⟩, ⟨57, true, (137519/500000)⟩, ⟨236, true, (199653/1000000)⟩, ⟨267, true, (38149/250000)⟩, ⟨246, true, (53773/200000)⟩, ⟨689, true, (193327/1000000)⟩, ⟨678, true, (117481/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨178, true, (63073/500000)⟩, ⟨69, true, (12151/125000)⟩, ⟨168, true, (29519/250000)⟩, ⟨578, true, (5939/62500)⟩, ⟨469, true, (244361/1000000)⟩, ⟨256, true, (45601/250000)⟩, ⟨78, true, (197167/1000000)⟩, ⟨36, true, (97603/500000)⟩, ⟨369, true, (174507/1000000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨138, true, (225231/1000000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨145, false, (65532491049551/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (12140961657907/50200000000000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (63709131097/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨39, true, (30590242952423/62750000000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 27, 41, 43, 47, 48, 52, 53, 54, 56, 57, 60, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 109, 110, 111, 112, 114, 115, 117, 118, 119, 121, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [36, 61, 10, 27, 92, 89, 88], ⟨27, true, (64469/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [37, 62, 11, 28, 88, 87, 86], ⟨37, true, (82293/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [38, 63, 12, 29, 73, 37, 35], ⟨137, true, (72189/250000)⟩⟩, ⟨.polynomial 0, [34, 12, 72], ⟨13, true, (421449/1000000)⟩⟩, ⟨.polynomial 73, [21, 34, 31], ⟨58, true, (567229/1000000)⟩⟩, ⟨.polynomial 74, [88, 30, 20], ⟨59, true, (49639/125000)⟩⟩, ⟨.polynomial 2, [24, 14, 75], ⟨123, true, (202231/500000)⟩⟩, ⟨.polynomial 3, [25, 81, 39], ⟨239, true, (11679/25000)⟩⟩]
def state13 : List Endpoint := [⟨239, true, (11679/25000)⟩, ⟨123, true, (202231/500000)⟩, ⟨59, true, (49639/125000)⟩, ⟨58, true, (567229/1000000)⟩, ⟨13, true, (421449/1000000)⟩, ⟨137, true, (72189/250000)⟩, ⟨37, true, (82293/250000)⟩, ⟨27, true, (64469/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [86, 11, 13], ⟨248, true, (397971/1000000)⟩⟩, ⟨.polynomial 76, [29, 83, 37], ⟨249, true, (303113/500000)⟩⟩, ⟨.polynomial 77, [39, 84, 25], ⟨259, true, (120577/250000)⟩⟩, ⟨.polynomial 78, [19, 30, 17], ⟨127, true, (77603/200000)⟩⟩, ⟨.polynomial 4, [31, 86, 26], ⟨279, true, (400733/1000000)⟩⟩, ⟨.polynomial 79, [88, 87, 34], ⟨289, true, (264089/500000)⟩⟩, ⟨.polynomial 80, [84, 16, 30], ⟨356, true, (95553/200000)⟩⟩, ⟨.polynomial 5, [28, 20, 39], ⟨148, true, (6291/12500)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (6291/12500)⟩, ⟨356, true, (95553/200000)⟩, ⟨289, true, (264089/500000)⟩, ⟨279, true, (400733/1000000)⟩, ⟨127, true, (77603/200000)⟩, ⟨259, true, (120577/250000)⟩, ⟨249, true, (303113/500000)⟩, ⟨248, true, (397971/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 81, [21, 28, 77], ⟨489, true, (414083/1000000)⟩⟩, ⟨.polynomial 6, [28, 44, 41], ⟨158, true, (257001/500000)⟩⟩, ⟨.polynomial 9, [105, 90, 104, 52, 78], ⟨358, true, (58297/500000)⟩⟩, ⟨.polynomial 10, [15, 91, 105, 92, 79], ⟨138, true, (14337/62500)⟩⟩, ⟨.polynomial 82, [99, 86, 98, 87, 21], ⟨245, true, (221033/1000000)⟩⟩, ⟨.polynomial 83, [100, 26, 99, 5, 71], ⟨147, true, (258281/1000000)⟩⟩, ⟨.polynomial 84, [100, 5, 12, 27, 72], ⟨479, true, (106049/500000)⟩⟩, ⟨.polynomial 85, [96, 86, 56, 90, 46], ⟨149, true, (2097/20000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (2097/20000)⟩, ⟨479, true, (106049/500000)⟩, ⟨147, true, (258281/1000000)⟩, ⟨245, true, (221033/1000000)⟩, ⟨138, true, (14337/62500)⟩, ⟨358, true, (58297/500000)⟩, ⟨158, true, (257001/500000)⟩, ⟨489, true, (414083/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 18, [6, 86, 87, 50, 63], ⟨189, true, (70437/500000)⟩⟩, ⟨.polynomial 86, [111, 8, 106, 97, 81], ⟨389, true, (101033/500000)⟩⟩, ⟨.polynomial 26, [95, 20, 88, 113, 59, 109, 81], ⟨369, true, (37241/200000)⟩⟩, ⟨.polynomial 30, [98, 105, 24, 6, 97, 106, 81], ⟨157, true, (76237/250000)⟩⟩, ⟨.polynomial 30, [99, 106, 25, 7, 98, 107, 28], ⟨234, true, (452401/1000000)⟩⟩, ⟨.polynomial 87, [97, 19, 90, 0, 3, 107, 79], ⟨379, true, (210467/1000000)⟩⟩, ⟨.polynomial 33, [117, 104, 15, 118, 113, 22, 76], ⟨36, true, (218061/1000000)⟩⟩, ⟨.polynomial 88, [102, 105, 100, 20, 16, 107, 82], ⟨156, true, (54983/250000)⟩⟩]
def state16 : List Endpoint := [⟨156, true, (54983/250000)⟩, ⟨36, true, (218061/1000000)⟩, ⟨379, true, (210467/1000000)⟩, ⟨234, true, (452401/1000000)⟩, ⟨157, true, (76237/250000)⟩, ⟨369, true, (37241/200000)⟩, ⟨389, true, (101033/500000)⟩, ⟨189, true, (70437/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [111, 102, 20, 66, 110, 103, 33], ⟨235, true, (5137/10000)⟩⟩, ⟨.polynomial 39, [94, 104, 8, 103, 37, 14, 76], ⟨178, true, (126997/1000000)⟩⟩, ⟨.polynomial 40, [126, 103, 117, 27, 124, 105, 92], ⟨256, true, (47307/250000)⟩⟩, ⟨.polynomial 89, [125, 68, 109, 31, 123, 104, 87], ⟨69, true, (5043/50000)⟩⟩, ⟨.polynomial 90, [15, 33, 102, 29, 114, 107, 81], ⟨257, true, (38827/200000)⟩⟩, ⟨.polynomial 42, [57, 70, 111, 110, 27, 106, 89], ⟨469, true, (132539/500000)⟩⟩, ⟨.polynomial 43, [3, 71, 112, 109, 27, 107, 90], ⟨569, true, (56311/250000)⟩⟩, ⟨.polynomial 91, [106, 107, 23, 109, 104, 36, 77], ⟨347, true, (122061/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, true, (122061/1000000)⟩, ⟨569, true, (56311/250000)⟩, ⟨469, true, (132539/500000)⟩, ⟨257, true, (38827/200000)⟩, ⟨69, true, (5043/50000)⟩, ⟨256, true, (47307/250000)⟩, ⟨178, true, (126997/1000000)⟩, ⟨235, true, (5137/10000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 48, [24, 110, 20, 106, 112, 12, 85], ⟨578, true, (6881/62500)⟩⟩, ⟨.polynomial 49, [22, 50, 36, 110, 127, 9, 100], ⟨168, true, (127009/1000000)⟩⟩, ⟨.polynomial 92, [129, 103, 36, 110, 127, 1, 85], ⟨78, true, (42317/200000)⟩⟩, ⟨.polynomial 55, [14, 9, 122, 111, 36, 48, 88], ⟨278, true, (8183/40000)⟩⟩, ⟨.polynomial 56, [115, 105, 107, 112, 77, 3, 87], ⟨178, true, (129857/1000000)⟩⟩, ⟨.polynomial 58, [12, 106, 115, 31, 8, 19, 81], ⟨237, true, (9289/40000)⟩⟩, ⟨.polynomial 93, [15, 10, 19], ⟨39, true, (252563/500000)⟩⟩, ⟨.polynomial 94, [130, 56, 15], ⟨15, true, (17847/40000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (17847/40000)⟩, ⟨39, true, (252563/500000)⟩, ⟨237, true, (9289/40000)⟩, ⟨178, true, (129857/1000000)⟩, ⟨278, true, (8183/40000)⟩, ⟨78, true, (42317/200000)⟩, ⟨168, true, (127009/1000000)⟩, ⟨578, true, (6881/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨15, true, (17847/40000)⟩, ⟨39, true, (252563/500000)⟩, ⟨237, true, (9289/40000)⟩, ⟨178, true, (129857/1000000)⟩, ⟨278, true, (8183/40000)⟩, ⟨78, true, (42317/200000)⟩, ⟨168, true, (127009/1000000)⟩, ⟨578, true, (6881/62500)⟩, ⟨347, true, (122061/1000000)⟩, ⟨569, true, (56311/250000)⟩, ⟨469, true, (132539/500000)⟩, ⟨257, true, (38827/200000)⟩, ⟨69, true, (5043/50000)⟩, ⟨256, true, (47307/250000)⟩, ⟨156, true, (54983/250000)⟩, ⟨36, true, (218061/1000000)⟩, ⟨379, true, (210467/1000000)⟩, ⟨234, true, (452401/1000000)⟩, ⟨157, true, (76237/250000)⟩, ⟨369, true, (37241/200000)⟩, ⟨389, true, (101033/500000)⟩, ⟨189, true, (70437/500000)⟩, ⟨149, true, (2097/20000)⟩, ⟨479, true, (106049/500000)⟩, ⟨147, true, (258281/1000000)⟩, ⟨245, true, (221033/1000000)⟩, ⟨138, true, (14337/62500)⟩, ⟨358, true, (58297/500000)⟩, ⟨356, true, (95553/200000)⟩, ⟨289, true, (264089/500000)⟩, ⟨279, true, (400733/1000000)⟩, ⟨248, true, (397971/1000000)⟩, ⟨137, true, (72189/250000)⟩, ⟨37, true, (82293/250000)⟩, ⟨27, true, (64469/500000)⟩, ⟨147, false, (22679/62500)⟩, ⟨478, true, (1051/8000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨126, true, (111809/1000000)⟩, ⟨16, true, (133243/1000000)⟩, ⟨579, true, (28571/125000)⟩, ⟨567, true, (181463/1000000)⟩, ⟨57, true, (137519/500000)⟩, ⟨246, true, (53773/200000)⟩, ⟨678, true, (117481/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨145, false, (65532491049551/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (63709131097/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 39, 45, 46, 47, 49, 53, 55, 56, 57, 58, 64, 65, 68, 70, 71, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 95, [94, 12, 9], ⟨59, true, (13097/31250)⟩⟩, ⟨.polynomial 60, [3, 12, 83], ⟨235, true, (1623/3125)⟩⟩, ⟨.polynomial 62, [92, 91, 37], ⟨127, true, (9381/20000)⟩⟩, ⟨.polynomial 96, [93, 34, 56], ⟨128, true, (501323/1000000)⟩⟩, ⟨.polynomial 97, [47, 90, 14], ⟨249, true, (626943/1000000)⟩⟩, ⟨.polynomial 63, [94, 9, 41], ⟨248, true, (8579/20000)⟩⟩, ⟨.polynomial 64, [19, 92, 15], ⟨259, true, (31717/62500)⟩⟩, ⟨.polynomial 98, [18, 11, 14], ⟨258, true, (254403/500000)⟩⟩]
def state19 : List Endpoint := [⟨258, true, (254403/500000)⟩, ⟨259, true, (31717/62500)⟩, ⟨248, true, (8579/20000)⟩, ⟨249, true, (626943/1000000)⟩, ⟨128, true, (501323/1000000)⟩, ⟨127, true, (9381/20000)⟩, ⟨235, true, (1623/3125)⟩, ⟨59, true, (13097/31250)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 67, [90, 24, 48], ⟨359, true, (106407/200000)⟩⟩, ⟨.polynomial 68, [33, 45, 12], ⟨148, true, (519513/1000000)⟩⟩, ⟨.polynomial 69, [46, 33, 83], ⟨489, true, (436473/1000000)⟩⟩, ⟨.polynomial 70, [29, 18, 14], ⟨158, true, (544901/1000000)⟩⟩, ⟨.polynomial 99, [53, 19, 56], ⟨568, true, (5113/12500)⟩⟩, ⟨.polynomial 71, [20, 53, 86], ⟨589, true, (26979/62500)⟩⟩, ⟨.polynomial 100, [31], ⟨123, true, (452401/1000000)⟩⟩, ⟨.polynomial 101, [15], ⟨13, true, (17847/40000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (17847/40000)⟩, ⟨123, true, (452401/1000000)⟩, ⟨589, true, (26979/62500)⟩, ⟨568, true, (5113/12500)⟩, ⟨158, true, (544901/1000000)⟩, ⟨489, true, (436473/1000000)⟩, ⟨148, true, (519513/1000000)⟩, ⟨359, true, (106407/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 98, 58, 49, 109, 62, 91], ⟨179, true, (60999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [87, 98, 56, 32, 16, 8, 92], ⟨569, true, (227587/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [88, 99, 57, 33, 23, 98, 21], ⟨678, true, (121887/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [86, 33, 58, 113, 123, 17, 4], ⟨236, true, (5743/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [87, 34, 59, 114, 123, 45, 110], ⟨246, true, (55973/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [88, 35, 60, 115, 55, 32, 18], ⟨267, true, (95013/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [89, 36, 61, 116, 121, 14, 18], ⟨268, true, (254469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [90, 37, 62, 117, 119, 50, 49], ⟨368, true, (158841/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (158841/1000000)⟩, ⟨268, true, (254469/1000000)⟩, ⟨267, true, (95013/500000)⟩, ⟨246, true, (55973/200000)⟩, ⟨236, true, (5743/25000)⟩, ⟨678, true, (121887/1000000)⟩, ⟨569, true, (227587/1000000)⟩, ⟨179, true, (60999/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [90, 32, 113, 26, 126, 121, 119], ⟨57, true, (137529/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [90, 107, 36, 27, 19, 109, 102], ⟨478, true, (33623/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [90, 107, 64, 6, 51, 73, 105], ⟨456, true, (17213/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [91, 108, 65, 7, 57, 43, 10], ⟨679, true, (88131/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [92, 109, 66, 8, 57, 48, 49], ⟨689, true, (25727/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [92, 48, 115, 9, 130, 13, 122], ⟨16, true, (136619/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [92, 4, 34, 119, 120, 20], ⟨147, true, (132563/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [93, 5, 35, 120, 26, 20], ⟨479, true, (224229/1000000)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (224229/1000000)⟩, ⟨147, true, (132563/500000)⟩, ⟨16, true, (136619/1000000)⟩, ⟨689, true, (25727/125000)⟩, ⟨679, true, (88131/500000)⟩, ⟨456, true, (17213/125000)⟩, ⟨478, true, (33623/250000)⟩, ⟨57, true, (137529/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (224229/1000000)⟩, ⟨147, true, (132563/500000)⟩, ⟨16, true, (136619/1000000)⟩, ⟨689, true, (25727/125000)⟩, ⟨679, true, (88131/500000)⟩, ⟨456, true, (17213/125000)⟩, ⟨478, true, (33623/250000)⟩, ⟨57, true, (137529/500000)⟩, ⟨368, true, (158841/1000000)⟩, ⟨268, true, (254469/1000000)⟩, ⟨267, true, (95013/500000)⟩, ⟨246, true, (55973/200000)⟩, ⟨236, true, (5743/25000)⟩, ⟨678, true, (121887/1000000)⟩, ⟨569, true, (227587/1000000)⟩, ⟨123, true, (452401/1000000)⟩, ⟨589, true, (26979/62500)⟩, ⟨568, true, (5113/12500)⟩, ⟨158, true, (544901/1000000)⟩, ⟨148, true, (519513/1000000)⟩, ⟨258, true, (254403/500000)⟩, ⟨259, true, (31717/62500)⟩, ⟨128, true, (501323/1000000)⟩, ⟨127, true, (9381/20000)⟩, ⟨39, true, (252563/500000)⟩, ⟨178, true, (129857/1000000)⟩, ⟨278, true, (8183/40000)⟩, ⟨78, true, (42317/200000)⟩, ⟨168, true, (127009/1000000)⟩, ⟨578, true, (6881/62500)⟩, ⟨469, true, (132539/500000)⟩, ⟨69, true, (5043/50000)⟩, ⟨256, true, (47307/250000)⟩, ⟨36, true, (218061/1000000)⟩, ⟨157, true, (76237/250000)⟩, ⟨369, true, (37241/200000)⟩, ⟨149, true, (2097/20000)⟩, ⟨138, true, (14337/62500)⟩, ⟨358, true, (58297/500000)⟩, ⟨356, true, (95553/200000)⟩, ⟨137, true, (72189/250000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨145, false, (65532491049551/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (50474640249/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (63709131097/125000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 25, 28, 29, 33, 35, 36, 37, 38, 39, 42, 44, 45, 47, 50, 51, 54, 58, 59, 60, 64, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [59, 6, 26, 86, 32, 5, 17], ⟨567, true, (195441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [60, 7, 27, 87, 22, 74, 17], ⟨579, true, (62401/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [60, 32, 85, 13, 89, 86], ⟨126, true, (14147/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 37, 43, 82, 84, 77, 22], ⟨478, true, (69197/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 74, 4, 0, 86, 41, 47], ⟨137, true, (73177/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [54, 75, 5, 1, 55, 41], ⟨147, false, (352921/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 5,1, true⟩, [55, 76, 6, 2, 57, 53, 78], ⟨157, false, (435169/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [52, 77, 5, 36, 106, 103, 102], ⟨27, true, (129459/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (129459/1000000)⟩, ⟨157, false, (435169/1000000)⟩, ⟨147, false, (352921/1000000)⟩, ⟨137, true, (73177/250000)⟩, ⟨478, true, (69197/500000)⟩, ⟨126, true, (14147/125000)⟩, ⟨579, true, (62401/250000)⟩, ⟨567, true, (195441/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 78, 6, 37, 102, 101, 32], ⟨37, true, (339987/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 79, 7, 38, 48, 17, 44], ⟨367, true, (10729/50000)⟩⟩, ⟨.polynomial 0, [43, 12, 88], ⟨13, true, (1399/3125)⟩⟩, ⟨.polynomial 73, [18, 38, 40], ⟨58, true, (596739/1000000)⟩⟩, ⟨.polynomial 74, [103, 43, 26], ⟨59, true, (421447/1000000)⟩⟩, ⟨.polynomial 3, [25, 96, 48], ⟨239, true, (20357/40000)⟩⟩, ⟨.polynomial 75, [100, 40, 10], ⟨248, true, (435969/1000000)⟩⟩, ⟨.polynomial 76, [26, 98, 45], ⟨249, true, (637943/1000000)⟩⟩]
def state24 : List Endpoint := [⟨249, true, (637943/1000000)⟩, ⟨248, true, (435969/1000000)⟩, ⟨239, true, (20357/40000)⟩, ⟨59, true, (421447/1000000)⟩, ⟨58, true, (596739/1000000)⟩, ⟨13, true, (1399/3125)⟩, ⟨367, true, (10729/50000)⟩, ⟨37, true, (339987/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 77, [48, 99, 30], ⟨259, true, (101963/200000)⟩⟩, ⟨.polynomial 4, [27, 100, 21], ⟨279, true, (57411/125000)⟩⟩, ⟨.polynomial 79, [27, 101, 21], ⟨289, true, (110657/200000)⟩⟩, ⟨.polynomial 80, [98, 9, 18], ⟨356, true, (503021/1000000)⟩⟩, ⟨.polynomial 5, [21, 16, 45], ⟨148, true, (533377/1000000)⟩⟩, ⟨.polynomial 81, [17, 21, 91], ⟨489, true, (455623/1000000)⟩⟩, ⟨.polynomial 10, [11, 103, 115, 104, 91], ⟨138, true, (232437/1000000)⟩⟩, ⟨.polynomial 82, [110, 98, 109, 99, 17], ⟨245, true, (11363/50000)⟩⟩]
def state25 : List Endpoint := [⟨245, true, (11363/50000)⟩, ⟨138, true, (232437/1000000)⟩, ⟨489, true, (455623/1000000)⟩, ⟨148, true, (533377/1000000)⟩, ⟨356, true, (503021/1000000)⟩, ⟨289, true, (110657/200000)⟩, ⟨279, true, (57411/125000)⟩, ⟨259, true, (101963/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 83, [111, 20, 110, 3, 83], ⟨147, true, (34077/125000)⟩⟩, ⟨.polynomial 84, [111, 3, 9, 21, 84], ⟨479, true, (234551/1000000)⟩⟩, ⟨.polynomial 18, [44, 97, 98, 54, 74], ⟨189, true, (149751/1000000)⟩⟩, ⟨.polynomial 102, [113, 61, 50, 102, 21], ⟨257, true, (5099/25000)⟩⟩, ⟨.polynomial 86, [121, 6, 117, 109, 93], ⟨389, true, (26857/125000)⟩⟩, ⟨.polynomial 26, [107, 16, 100, 123, 72, 120, 93], ⟨369, true, (94817/500000)⟩⟩, ⟨.polynomial 27, [48, 127, 52, 121, 50, 32, 87], ⟨68, true, (51331/250000)⟩⟩, ⟨.polynomial 30, [111, 117, 26, 7, 110, 118, 94], ⟨157, true, (309033/1000000)⟩⟩]
def state26 : List Endpoint := [⟨157, true, (309033/1000000)⟩, ⟨68, true, (51331/250000)⟩, ⟨369, true, (94817/500000)⟩, ⟨389, true, (26857/125000)⟩, ⟨257, true, (5099/25000)⟩, ⟨189, true, (149751/1000000)⟩, ⟨479, true, (234551/1000000)⟩, ⟨147, true, (34077/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨157, true, (309033/1000000)⟩, ⟨68, true, (51331/250000)⟩, ⟨369, true, (94817/500000)⟩, ⟨389, true, (26857/125000)⟩, ⟨257, true, (5099/25000)⟩, ⟨189, true, (149751/1000000)⟩, ⟨479, true, (234551/1000000)⟩, ⟨147, true, (34077/125000)⟩, ⟨245, true, (11363/50000)⟩, ⟨138, true, (232437/1000000)⟩, ⟨148, true, (533377/1000000)⟩, ⟨356, true, (503021/1000000)⟩, ⟨289, true, (110657/200000)⟩, ⟨279, true, (57411/125000)⟩, ⟨259, true, (101963/200000)⟩, ⟨249, true, (637943/1000000)⟩, ⟨248, true, (435969/1000000)⟩, ⟨239, true, (20357/40000)⟩, ⟨59, true, (421447/1000000)⟩, ⟨58, true, (596739/1000000)⟩, ⟨13, true, (1399/3125)⟩, ⟨37, true, (339987/1000000)⟩, ⟨27, true, (129459/1000000)⟩, ⟨157, false, (435169/1000000)⟩, ⟨147, false, (352921/1000000)⟩, ⟨137, true, (73177/250000)⟩, ⟨478, true, (69197/500000)⟩, ⟨126, true, (14147/125000)⟩, ⟨579, true, (62401/250000)⟩, ⟨567, true, (195441/1000000)⟩, ⟨16, true, (136619/1000000)⟩, ⟨57, true, (137529/500000)⟩, ⟨246, true, (55973/200000)⟩, ⟨678, true, (121887/1000000)⟩, ⟨123, true, (452401/1000000)⟩, ⟨127, true, (9381/20000)⟩, ⟨39, true, (252563/500000)⟩, ⟨178, true, (129857/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨358, true, (58297/500000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨158, false, (686675284/984390625)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 39, 43, 45, 47, 55, 56, 57, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 30, [77, 83, 25, 8, 76, 84, 23], ⟨234, true, (29293/62500)⟩⟩, ⟨.polynomial 87, [75, 16, 68, 0, 4, 84, 58], ⟨379, true, (220617/1000000)⟩⟩, ⟨.polynomial 33, [92, 82, 13, 93, 89, 19, 55], ⟨36, true, (28359/125000)⟩⟩, ⟨.polynomial 88, [80, 83, 78, 17, 14, 84, 61], ⟨156, true, (113491/500000)⟩⟩, ⟨.polynomial 35, [100, 80, 87, 94, 26, 47, 64], ⟨47, true, (137599/1000000)⟩⟩, ⟨.polynomial 37, [89, 81, 40, 48, 88, 82, 29], ⟨235, true, (557149/1000000)⟩⟩, ⟨.polynomial 40, [101, 81, 93, 40, 99, 83, 71], ⟨256, true, (195983/1000000)⟩⟩, ⟨.polynomial 89, [100, 49, 87, 27, 98, 82, 66], ⟨69, true, (26139/250000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (26139/250000)⟩, ⟨256, true, (195983/1000000)⟩, ⟨235, true, (557149/1000000)⟩, ⟨47, true, (137599/1000000)⟩, ⟨156, true, (113491/500000)⟩, ⟨36, true, (28359/125000)⟩, ⟨379, true, (220617/1000000)⟩, ⟨234, true, (29293/62500)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 42, [40, 50, 88, 87, 23, 83, 67], ⟨469, true, (272637/1000000)⟩⟩, ⟨.polynomial 43, [2, 51, 89, 86, 23, 84, 68], ⟨569, true, (231017/1000000)⟩⟩, ⟨.polynomial 91, [83, 84, 20, 86, 81, 35, 56], ⟨347, true, (633/5000)⟩⟩, ⟨.polynomial 48, [21, 87, 20, 83, 89, 11, 63], ⟨578, true, (57023/500000)⟩⟩, ⟨.polynomial 49, [51, 42, 31, 87, 101, 8, 78], ⟨168, true, (132163/1000000)⟩⟩, ⟨.polynomial 92, [103, 80, 31, 87, 49, 1, 63], ⟨78, true, (219819/1000000)⟩⟩, ⟨.polynomial 55, [13, 51, 98, 88, 48, 40, 66], ⟨278, true, (27409/125000)⟩⟩, ⟨.polynomial 56, [92, 82, 84, 89, 57, 3, 65], ⟨178, true, (13083/100000)⟩⟩]
def state28 : List Endpoint := [⟨178, true, (13083/100000)⟩, ⟨278, true, (27409/125000)⟩, ⟨78, true, (219819/1000000)⟩, ⟨168, true, (132163/1000000)⟩, ⟨578, true, (57023/500000)⟩, ⟨347, true, (633/5000)⟩, ⟨569, true, (231017/1000000)⟩, ⟨469, true, (272637/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [10, 83, 92, 28, 20, 19, 60], ⟨237, true, (250939/1000000)⟩⟩, ⟨.polynomial 93, [14, 9, 19], ⟨39, true, (260531/500000)⟩⟩, ⟨.polynomial 94, [105, 48, 14], ⟨15, true, (456601/1000000)⟩⟩, ⟨.polynomial 95, [106, 11, 9], ⟨59, true, (428573/1000000)⟩⟩, ⟨.polynomial 103, [3, 103, 9], ⟨234, true, (470539/1000000)⟩⟩, ⟨.polynomial 62, [105, 104, 45], ⟨127, true, (478993/1000000)⟩⟩, ⟨.polynomial 96, [106, 38, 71], ⟨128, true, (539321/1000000)⟩⟩, ⟨.polynomial 97, [55, 103, 14], ⟨249, true, (322751/500000)⟩⟩]
def state29 : List Endpoint := [⟨249, true, (322751/500000)⟩, ⟨128, true, (539321/1000000)⟩, ⟨127, true, (478993/1000000)⟩, ⟨234, true, (470539/1000000)⟩, ⟨59, true, (428573/1000000)⟩, ⟨15, true, (456601/1000000)⟩, ⟨39, true, (260531/500000)⟩, ⟨237, true, (250939/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 64, [17, 104, 14], ⟨259, true, (13/25)⟩⟩, ⟨.polynomial 98, [29, 10, 13], ⟨258, true, (268639/500000)⟩⟩, ⟨.polynomial 67, [102, 24, 54], ⟨359, true, (563221/1000000)⟩⟩, ⟨.polynomial 68, [34, 53, 11], ⟨148, true, (6773/12500)⟩⟩, ⟨.polynomial 69, [54, 34, 95], ⟨489, true, (93189/200000)⟩⟩, ⟨.polynomial 70, [29, 17, 13], ⟨158, true, (553909/1000000)⟩⟩, ⟨.polynomial 99, [59, 18, 63], ⟨568, true, (215687/500000)⟩⟩, ⟨.polynomial 71, [19, 59, 98], ⟨589, true, (9133/20000)⟩⟩]
def state30 : List Endpoint := [⟨589, true, (9133/20000)⟩, ⟨568, true, (215687/500000)⟩, ⟨158, true, (553909/1000000)⟩, ⟨489, true, (93189/200000)⟩, ⟨148, true, (6773/12500)⟩, ⟨359, true, (563221/1000000)⟩, ⟨258, true, (268639/500000)⟩, ⟨259, true, (13/25)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 100, [11], ⟨123, true, (470539/1000000)⟩⟩, ⟨.polynomial 101, [14], ⟨13, true, (456601/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [100, 110, 65, 55, 120, 76, 103], ⟨179, true, (61/500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [100, 110, 65, 32, 15, 8, 104], ⟨569, true, (118811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [98, 32, 66, 123, 133, 30, 3], ⟨236, true, (242279/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [99, 33, 67, 124, 133, 45, 121], ⟨246, true, (17579/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [100, 34, 68, 125, 60, 42, 16], ⟨267, true, (97067/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [101, 35, 69, 126, 131, 13, 16], ⟨268, true, (33461/125000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (33461/125000)⟩, ⟨267, true, (97067/500000)⟩, ⟨246, true, (17579/62500)⟩, ⟨236, true, (242279/1000000)⟩, ⟨569, true, (118811/500000)⟩, ⟨179, true, (61/500)⟩, ⟨13, true, (456601/1000000)⟩, ⟨123, true, (470539/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [102, 36, 70, 127, 129, 79, 49], ⟨368, true, (32023/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [102, 30, 124, 24, 136, 131, 129], ⟨57, true, (275063/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [102, 118, 46, 25, 135, 39, 129], ⟨67, true, (129261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [102, 118, 70, 6, 51, 86, 116], ⟨456, true, (138587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [103, 119, 71, 7, 57, 42, 9], ⟨679, true, (93219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [104, 120, 72, 8, 57, 48, 50], ⟨689, true, (217777/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [104, 48, 126, 9, 140, 12, 132], ⟨16, true, (137907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [105, 49, 127, 10, 32, 121, 114], ⟨678, true, (78/625)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (78/625)⟩, ⟨16, true, (137907/1000000)⟩, ⟨689, true, (217777/1000000)⟩, ⟨679, true, (93219/500000)⟩, ⟨456, true, (138587/1000000)⟩, ⟨67, true, (129261/1000000)⟩, ⟨57, true, (275063/1000000)⟩, ⟨368, true, (32023/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨678, true, (78/625)⟩, ⟨16, true, (137907/1000000)⟩, ⟨689, true, (217777/1000000)⟩, ⟨679, true, (93219/500000)⟩, ⟨456, true, (138587/1000000)⟩, ⟨67, true, (129261/1000000)⟩, ⟨57, true, (275063/1000000)⟩, ⟨368, true, (32023/200000)⟩, ⟨268, true, (33461/125000)⟩, ⟨267, true, (97067/500000)⟩, ⟨246, true, (17579/62500)⟩, ⟨236, true, (242279/1000000)⟩, ⟨569, true, (118811/500000)⟩, ⟨179, true, (61/500)⟩, ⟨123, true, (470539/1000000)⟩, ⟨589, true, (9133/20000)⟩, ⟨568, true, (215687/500000)⟩, ⟨158, true, (553909/1000000)⟩, ⟨489, true, (93189/200000)⟩, ⟨148, true, (6773/12500)⟩, ⟨258, true, (268639/500000)⟩, ⟨259, true, (13/25)⟩, ⟨249, true, (322751/500000)⟩, ⟨128, true, (539321/1000000)⟩, ⟨127, true, (478993/1000000)⟩, ⟨39, true, (260531/500000)⟩, ⟨178, true, (13083/100000)⟩, ⟨278, true, (27409/125000)⟩, ⟨78, true, (219819/1000000)⟩, ⟨168, true, (132163/1000000)⟩, ⟨578, true, (57023/500000)⟩, ⟨347, true, (633/5000)⟩, ⟨469, true, (272637/1000000)⟩, ⟨69, true, (26139/250000)⟩, ⟨256, true, (195983/1000000)⟩, ⟨235, true, (557149/1000000)⟩, ⟨47, true, (137599/1000000)⟩, ⟨156, true, (113491/500000)⟩, ⟨36, true, (28359/125000)⟩, ⟨379, true, (220617/1000000)⟩, ⟨157, true, (309033/1000000)⟩, ⟨68, true, (51331/250000)⟩, ⟨369, true, (94817/500000)⟩, ⟨138, true, (232437/1000000)⟩, ⟨356, true, (503021/1000000)⟩, ⟨137, true, (73177/250000)⟩, ⟨478, true, (69197/500000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 57, 59, 73, 74, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [63, 46, 27, 89, 90, 19], ⟨147, true, (274029/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [64, 47, 28, 90, 23, 19], ⟨479, true, (29769/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [65, 48, 29, 91, 36, 6, 18], ⟨567, true, (8069/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [66, 49, 30, 92, 24, 79, 18], ⟨579, true, (259791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 36, 90, 14, 94, 91], ⟨126, true, (2267/20000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,7, true⟩, [66, 42, 0, 39, 94, 83, 4], ⟨467, true, (136669/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 46, 51, 88, 90, 83, 25], ⟨478, true, (14077/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [62, 80, 5, 0, 92, 50, 57], ⟨137, true, (295047/1000000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (295047/1000000)⟩, ⟨478, true, (14077/100000)⟩, ⟨467, true, (136669/1000000)⟩, ⟨126, true, (2267/20000)⟩, ⟨579, true, (259791/1000000)⟩, ⟨567, true, (8069/40000)⟩, ⟨479, true, (29769/125000)⟩, ⟨147, true, (274029/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [63, 81, 6, 1, 64, 55], ⟨147, false, (349843/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [61, 82, 5, 39, 110, 107, 106], ⟨27, true, (129711/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [62, 83, 6, 40, 106, 105, 35], ⟨37, true, (345173/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [63, 84, 7, 41, 55, 18, 53], ⟨367, true, (220263/1000000)⟩⟩, ⟨.polynomial 104, [1, 48, 43], ⟨34, true, (152343/250000)⟩⟩, ⟨.polynomial 0, [51, 14, 94], ⟨13, true, (457779/1000000)⟩⟩, ⟨.polynomial 73, [20, 42, 44], ⟨58, true, (19029/31250)⟩⟩, ⟨.polynomial 74, [108, 48, 27], ⟨59, true, (217589/500000)⟩⟩]
def state34 : List Endpoint := [⟨59, true, (217589/500000)⟩, ⟨58, true, (19029/31250)⟩, ⟨13, true, (457779/1000000)⟩, ⟨34, true, (152343/250000)⟩, ⟨367, true, (220263/1000000)⟩, ⟨37, true, (345173/1000000)⟩, ⟨27, true, (129711/1000000)⟩, ⟨147, false, (349843/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 105, [17, 57, 45], ⟨18, true, (237697/500000)⟩⟩, ⟨.polynomial 106, [22, 50, 20], ⟨79, true, (84051/200000)⟩⟩, ⟨.polynomial 107, [59, 51, 20], ⟨89, true, (527657/1000000)⟩⟩, ⟨.polynomial 75, [108, 46, 12], ⟨248, true, (226521/500000)⟩⟩, ⟨.polynomial 76, [30, 106, 52], ⟨249, true, (646901/1000000)⟩⟩, ⟨.polynomial 77, [55, 107, 33], ⟨259, true, (105321/200000)⟩⟩, ⟨.polynomial 4, [31, 108, 25], ⟨279, true, (118393/250000)⟩⟩, ⟨.polynomial 79, [31, 109, 25], ⟨289, true, (115693/200000)⟩⟩]
def state35 : List Endpoint := [⟨289, true, (115693/200000)⟩, ⟨279, true, (118393/250000)⟩, ⟨259, true, (105321/200000)⟩, ⟨249, true, (646901/1000000)⟩, ⟨248, true, (226521/500000)⟩, ⟨89, true, (527657/1000000)⟩, ⟨79, true, (84051/200000)⟩, ⟨18, true, (237697/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 80, [106, 12, 21], ⟨356, true, (128747/250000)⟩⟩, ⟨.polynomial 108, [107, 64, 21], ⟨359, true, (17919/31250)⟩⟩, ⟨.polynomial 5, [25, 19, 52], ⟨148, true, (545629/1000000)⟩⟩, ⟨.polynomial 109, [21, 20, 27], ⟨468, true, (402239/1000000)⟩⟩, ⟨.polynomial 81, [21, 26, 101], ⟨489, true, (235961/500000)⟩⟩, ⟨.polynomial 82, [119, 107, 118, 108, 20], ⟨245, true, (11463/50000)⟩⟩, ⟨.polynomial 83, [120, 23, 119, 3, 93], ⟨147, true, (277813/1000000)⟩⟩, ⟨.polynomial 110, [41, 24, 120, 3, 94], ⟨467, true, (138227/1000000)⟩⟩]
def state36 : List Endpoint := [⟨467, true, (138227/1000000)⟩, ⟨147, true, (277813/1000000)⟩, ⟨245, true, (11463/50000)⟩, ⟨489, true, (235961/500000)⟩, ⟨468, true, (402239/1000000)⟩, ⟨148, true, (545629/1000000)⟩, ⟨359, true, (17919/31250)⟩, ⟨356, true, (128747/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨467, true, (138227/1000000)⟩, ⟨147, true, (277813/1000000)⟩, ⟨245, true, (11463/50000)⟩, ⟨489, true, (235961/500000)⟩, ⟨148, true, (545629/1000000)⟩, ⟨359, true, (17919/31250)⟩, ⟨356, true, (128747/250000)⟩, ⟨289, true, (115693/200000)⟩, ⟨279, true, (118393/250000)⟩, ⟨259, true, (105321/200000)⟩, ⟨249, true, (646901/1000000)⟩, ⟨248, true, (226521/500000)⟩, ⟨89, true, (527657/1000000)⟩, ⟨79, true, (84051/200000)⟩, ⟨18, true, (237697/500000)⟩, ⟨59, true, (217589/500000)⟩, ⟨58, true, (19029/31250)⟩, ⟨13, true, (457779/1000000)⟩, ⟨34, true, (152343/250000)⟩, ⟨27, true, (129711/1000000)⟩, ⟨147, false, (349843/1000000)⟩, ⟨137, true, (295047/1000000)⟩, ⟨478, true, (14077/100000)⟩, ⟨126, true, (2267/20000)⟩, ⟨579, true, (259791/1000000)⟩, ⟨567, true, (8069/40000)⟩, ⟨678, true, (78/625)⟩, ⟨16, true, (137907/1000000)⟩, ⟨246, true, (17579/62500)⟩, ⟨236, true, (242279/1000000)⟩, ⟨569, true, (118811/500000)⟩, ⟨179, true, (61/500)⟩, ⟨123, true, (470539/1000000)⟩, ⟨158, true, (553909/1000000)⟩, ⟨258, true, (268639/500000)⟩, ⟨128, true, (539321/1000000)⟩, ⟨127, true, (478993/1000000)⟩, ⟨39, true, (260531/500000)⟩, ⟨178, true, (13083/100000)⟩, ⟨168, true, (132163/1000000)⟩, ⟨235, true, (557149/1000000)⟩, ⟨157, true, (309033/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨156, false, (1051548539/2520040000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 32, 33, 42, 43, 44, 45, 46, 49, 52, 55, 56, 57, 58, 61, 67, 72, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 84, [84, 3, 10, 22, 58], ⟨479, true, (15141/62500)⟩⟩, ⟨.polynomial 18, [34, 70, 71, 40, 50], ⟨189, true, (38227/250000)⟩⟩, ⟨.polynomial 102, [86, 43, 38, 75, 22], ⟨257, true, (209483/1000000)⟩⟩, ⟨.polynomial 111, [87, 41, 39, 25, 23], ⟨278, true, (56879/250000)⟩⟩, ⟨.polynomial 112, [94, 76, 20, 83, 68], ⟨358, true, (23547/200000)⟩⟩, ⟨.polynomial 113, [95, 9, 19, 84, 69], ⟨138, true, (237551/1000000)⟩⟩, ⟨.polynomial 86, [96, 9, 18, 85, 70], ⟨389, true, (44501/200000)⟩⟩, ⟨.polynomial 26, [83, 22, 76, 98, 52, 95, 70], ⟨369, true, (191569/1000000)⟩⟩]
def state37 : List Endpoint := [⟨369, true, (191569/1000000)⟩, ⟨389, true, (44501/200000)⟩, ⟨138, true, (237551/1000000)⟩, ⟨358, true, (23547/200000)⟩, ⟨278, true, (56879/250000)⟩, ⟨257, true, (209483/1000000)⟩, ⟨189, true, (38227/250000)⟩, ⟨479, true, (15141/62500)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 114, [48, 35, 86, 102, 40, 96, 64], ⟨36, true, (116511/500000)⟩⟩, ⟨.polynomial 27, [42, 103, 44, 97, 43, 36, 65], ⟨68, true, (43269/200000)⟩⟩, ⟨.polynomial 30, [88, 94, 31, 12, 87, 95, 72], ⟨157, true, (77683/250000)⟩⟩, ⟨.polynomial 88, [89, 92, 87, 20, 17, 93, 70], ⟨156, true, (115393/500000)⟩⟩, ⟨.polynomial 35, [109, 89, 96, 103, 31, 58, 73], ⟨47, true, (137641/1000000)⟩⟩, ⟨.polynomial 37, [98, 90, 49, 59, 97, 91, 33], ⟨235, true, (282819/500000)⟩⟩, ⟨.polynomial 40, [110, 90, 102, 46, 108, 92, 80], ⟨256, true, (198539/1000000)⟩⟩, ⟨.polynomial 89, [109, 60, 96, 32, 107, 91, 75], ⟨69, true, (105979/1000000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (105979/1000000)⟩, ⟨256, true, (198539/1000000)⟩, ⟨235, true, (282819/500000)⟩, ⟨47, true, (137641/1000000)⟩, ⟨156, true, (115393/500000)⟩, ⟨157, true, (77683/250000)⟩, ⟨68, true, (43269/200000)⟩, ⟨36, true, (116511/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [44, 61, 97, 96, 26, 92, 76], ⟨469, true, (274293/1000000)⟩⟩, ⟨.polynomial 48, [21, 94, 11, 90, 96, 6, 71], ⟨578, true, (116069/1000000)⟩⟩, ⟨.polynomial 49, [13, 45, 34, 94, 108, 6, 85], ⟨168, true, (134657/1000000)⟩⟩, ⟨.polynomial 115, [110, 88, 24, 46, 34, 95, 84], ⟨156, true, (231743/1000000)⟩⟩, ⟨.polynomial 92, [111, 88, 35, 95, 57, 2, 72], ⟨78, true, (14083/62500)⟩⟩, ⟨.polynomial 56, [99, 89, 91, 96, 66, 3, 73], ⟨178, true, (2052/15625)⟩⟩, ⟨.polynomial 116, [40, 90, 101, 35, 112, 21, 86], ⟨379, true, (7039/31250)⟩⟩, ⟨.polynomial 58, [9, 91, 100, 30, 20, 16, 70], ⟨237, true, (261039/1000000)⟩⟩]
def state39 : List Endpoint := [⟨237, true, (261039/1000000)⟩, ⟨379, true, (7039/31250)⟩, ⟨178, true, (2052/15625)⟩, ⟨78, true, (14083/62500)⟩, ⟨156, true, (231743/1000000)⟩, ⟨168, true, (134657/1000000)⟩, ⟨578, true, (116069/1000000)⟩, ⟨469, true, (274293/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 117, [70, 92, 97, 17, 101, 27, 71], ⟨347, true, (65099/500000)⟩⟩, ⟨.polynomial 118, [16, 52, 101], ⟨13, true, (463929/1000000)⟩⟩, ⟨.polynomial 93, [17, 10, 18], ⟨39, true, (53057/100000)⟩⟩, ⟨.polynomial 95, [115, 11, 57], ⟨59, true, (436601/1000000)⟩⟩, ⟨.polynomial 103, [4, 112, 3], ⟨234, true, (484237/1000000)⟩⟩, ⟨.polynomial 61, [58, 110, 21], ⟨239, true, (8232/15625)⟩⟩, ⟨.polynomial 62, [115, 114, 50], ⟨127, true, (482071/1000000)⟩⟩, ⟨.polynomial 96, [116, 42, 82], ⟨128, true, (278197/500000)⟩⟩]
def state40 : List Endpoint := [⟨128, true, (278197/500000)⟩, ⟨127, true, (482071/1000000)⟩, ⟨239, true, (8232/15625)⟩, ⟨234, true, (484237/1000000)⟩, ⟨59, true, (436601/1000000)⟩, ⟨39, true, (53057/100000)⟩, ⟨13, true, (463929/1000000)⟩, ⟨347, true, (65099/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 97, [60, 113, 15], ⟨249, true, (648557/1000000)⟩⟩, ⟨.polynomial 64, [18, 114, 63], ⟨259, true, (529161/1000000)⟩⟩, ⟨.polynomial 98, [31, 30, 16], ⟨258, true, (138267/250000)⟩⟩, ⟨.polynomial 67, [112, 12, 59], ⟨359, true, (578039/1000000)⟩⟩, ⟨.polynomial 68, [37, 58, 14], ⟨148, true, (549911/1000000)⟩⟩, ⟨.polynomial 119, [37, 59, 63], ⟨468, true, (403797/1000000)⟩⟩, ⟨.polynomial 69, [60, 37, 106], ⟨489, true, (238013/500000)⟩⟩, ⟨.polynomial 70, [28, 21, 17], ⟨158, true, (558129/1000000)⟩⟩]
def state41 : List Endpoint := [⟨158, true, (558129/1000000)⟩, ⟨489, true, (238013/500000)⟩, ⟨468, true, (403797/1000000)⟩, ⟨148, true, (549911/1000000)⟩, ⟨359, true, (578039/1000000)⟩, ⟨258, true, (138267/250000)⟩, ⟨259, true, (529161/1000000)⟩, ⟨249, true, (648557/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨158, true, (558129/1000000)⟩, ⟨489, true, (238013/500000)⟩, ⟨468, true, (403797/1000000)⟩, ⟨148, true, (549911/1000000)⟩, ⟨359, true, (578039/1000000)⟩, ⟨258, true, (138267/250000)⟩, ⟨259, true, (529161/1000000)⟩, ⟨249, true, (648557/1000000)⟩, ⟨128, true, (278197/500000)⟩, ⟨127, true, (482071/1000000)⟩, ⟨239, true, (8232/15625)⟩, ⟨234, true, (484237/1000000)⟩, ⟨59, true, (436601/1000000)⟩, ⟨39, true, (53057/100000)⟩, ⟨13, true, (463929/1000000)⟩, ⟨347, true, (65099/500000)⟩, ⟨237, true, (261039/1000000)⟩, ⟨379, true, (7039/31250)⟩, ⟨178, true, (2052/15625)⟩, ⟨78, true, (14083/62500)⟩, ⟨156, true, (231743/1000000)⟩, ⟨168, true, (134657/1000000)⟩, ⟨578, true, (116069/1000000)⟩, ⟨469, true, (274293/1000000)⟩, ⟨69, true, (105979/1000000)⟩, ⟨256, true, (198539/1000000)⟩, ⟨235, true, (282819/500000)⟩, ⟨47, true, (137641/1000000)⟩, ⟨68, true, (43269/200000)⟩, ⟨36, true, (116511/500000)⟩, ⟨369, true, (191569/1000000)⟩, ⟨389, true, (44501/200000)⟩, ⟨138, true, (237551/1000000)⟩, ⟨358, true, (23547/200000)⟩, ⟨278, true, (56879/250000)⟩, ⟨257, true, (209483/1000000)⟩, ⟨189, true, (38227/250000)⟩, ⟨245, true, (11463/50000)⟩, ⟨356, true, (128747/250000)⟩, ⟨289, true, (115693/200000)⟩, ⟨279, true, (118393/250000)⟩, ⟨27, true, (129711/1000000)⟩, ⟨137, true, (295047/1000000)⟩, ⟨478, true, (14077/100000)⟩, ⟨126, true, (2267/20000)⟩, ⟨579, true, (259791/1000000)⟩, ⟨567, true, (8069/40000)⟩, ⟨678, true, (78/625)⟩, ⟨16, true, (137907/1000000)⟩, ⟨179, true, (61/500)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 46, 47, 48, 59, 61, 62, 63, 64, 65, 66, 67, 71, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 99, [46, 22, 47], ⟨568, true, (221297/500000)⟩⟩, ⟨.polynomial 71, [23, 46, 76], ⟨589, true, (23443/50000)⟩⟩, ⟨.polynomial 100, [13], ⟨123, true, (484237/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [76, 86, 51, 32, 15, 7, 80], ⟨569, true, (242767/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [74, 24, 52, 99, 109, 30, 1], ⟨236, true, (246889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [75, 25, 53, 100, 109, 42, 97], ⟨246, true, (35217/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [76, 26, 54, 101, 47, 41, 15], ⟨267, true, (196031/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [77, 27, 55, 102, 107, 12, 15], ⟨268, true, (274201/1000000)⟩⟩]
def state42 : List Endpoint := [⟨268, true, (274201/1000000)⟩, ⟨267, true, (196031/1000000)⟩, ⟨246, true, (35217/125000)⟩, ⟨236, true, (246889/1000000)⟩, ⟨569, true, (242767/1000000)⟩, ⟨123, true, (484237/1000000)⟩, ⟨589, true, (23443/50000)⟩, ⟨568, true, (221297/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [78, 28, 56, 103, 105, 41, 40], ⟨368, true, (80993/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [78, 24, 100, 25, 112, 107, 105], ⟨57, true, (275067/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [78, 94, 45, 26, 111, 39, 105], ⟨67, true, (65977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [78, 94, 55, 6, 48, 65, 92], ⟨456, true, (138869/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [79, 95, 56, 7, 52, 29, 61], ⟨679, true, (23659/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [80, 96, 57, 8, 52, 44, 49], ⟨689, true, (112413/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 44, 102, 9, 116, 28, 108], ⟨16, true, (34703/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [81, 45, 103, 10, 49, 97, 90], ⟨678, true, (63611/500000)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (63611/500000)⟩, ⟨16, true, (34703/250000)⟩, ⟨689, true, (112413/500000)⟩, ⟨679, true, (23659/125000)⟩, ⟨456, true, (138869/1000000)⟩, ⟨67, true, (65977/500000)⟩, ⟨57, true, (275067/1000000)⟩, ⟨368, true, (80993/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [81, 59, 50, 107, 108, 19], ⟨147, true, (4352/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [82, 60, 51, 108, 11, 19], ⟨467, true, (69303/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [83, 61, 52, 109, 25, 19], ⟨479, true, (1521/6250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [84, 62, 53, 110, 109, 100, 19], ⟨157, true, (12439/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [85, 63, 54, 111, 45, 8, 19], ⟨567, true, (204653/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [86, 64, 55, 112, 27, 99, 19], ⟨579, true, (53193/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [86, 45, 110, 16, 114, 111], ⟨126, true, (113409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [75, 3, 65, 107, 109, 102, 26], ⟨478, true, (141629/1000000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (141629/1000000)⟩, ⟨126, true, (113409/1000000)⟩, ⟨579, true, (53193/200000)⟩, ⟨567, true, (204653/1000000)⟩, ⟨157, true, (12439/40000)⟩, ⟨479, true, (1521/6250)⟩, ⟨467, true, (69303/500000)⟩, ⟨147, true, (4352/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [81, 99, 5, 0, 35, 117, 34], ⟨237, true, (264133/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [82, 100, 6, 1, 112, 57, 78], ⟨137, true, (297653/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [83, 101, 7, 2, 84, 76], ⟨147, false, (348731/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [82, 102, 5, 49, 130, 127, 126], ⟨27, true, (129863/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [83, 103, 6, 50, 126, 125, 41], ⟨37, true, (348179/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [84, 104, 7, 51, 67, 20, 59], ⟨367, true, (4477/20000)⟩⟩, ⟨.polynomial 104, [1, 57, 45], ⟨34, true, (308009/500000)⟩⟩, ⟨.polynomial 0, [60, 16, 114], ⟨13, true, (232417/500000)⟩⟩]
def state45 : List Endpoint := [⟨13, true, (232417/500000)⟩, ⟨34, true, (308009/500000)⟩, ⟨367, true, (4477/20000)⟩, ⟨37, true, (348179/1000000)⟩, ⟨27, true, (129863/1000000)⟩, ⟨147, false, (348731/1000000)⟩, ⟨137, true, (297653/1000000)⟩, ⟨237, true, (264133/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨13, true, (232417/500000)⟩, ⟨34, true, (308009/500000)⟩, ⟨367, true, (4477/20000)⟩, ⟨37, true, (348179/1000000)⟩, ⟨27, true, (129863/1000000)⟩, ⟨147, false, (348731/1000000)⟩, ⟨137, true, (297653/1000000)⟩, ⟨237, true, (264133/1000000)⟩, ⟨478, true, (141629/1000000)⟩, ⟨126, true, (113409/1000000)⟩, ⟨579, true, (53193/200000)⟩, ⟨567, true, (204653/1000000)⟩, ⟨157, true, (12439/40000)⟩, ⟨479, true, (1521/6250)⟩, ⟨467, true, (69303/500000)⟩, ⟨147, true, (4352/15625)⟩, ⟨678, true, (63611/500000)⟩, ⟨16, true, (34703/250000)⟩, ⟨689, true, (112413/500000)⟩, ⟨679, true, (23659/125000)⟩, ⟨67, true, (65977/500000)⟩, ⟨57, true, (275067/1000000)⟩, ⟨268, true, (274201/1000000)⟩, ⟨267, true, (196031/1000000)⟩, ⟨246, true, (35217/125000)⟩, ⟨236, true, (246889/1000000)⟩, ⟨569, true, (242767/1000000)⟩, ⟨123, true, (484237/1000000)⟩, ⟨258, true, (138267/250000)⟩, ⟨128, true, (278197/500000)⟩, ⟨127, true, (482071/1000000)⟩, ⟨39, true, (53057/100000)⟩, ⟨379, true, (7039/31250)⟩, ⟨178, true, (2052/15625)⟩, ⟨78, true, (14083/62500)⟩, ⟨168, true, (134657/1000000)⟩, ⟨578, true, (116069/1000000)⟩, ⟨469, true, (274293/1000000)⟩, ⟨69, true, (105979/1000000)⟩, ⟨256, true, (198539/1000000)⟩, ⟨68, true, (43269/200000)⟩, ⟨278, true, (56879/250000)⟩, ⟨257, true, (209483/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 37, 40, 41, 45, 49, 50, 51, 53, 54, 55, 56, 57, 60, 66, 67, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 73, [21, 34, 36], ⟨58, true, (38529/62500)⟩⟩, ⟨.polynomial 74, [89, 39, 27], ⟨59, true, (220873/500000)⟩⟩, ⟨.polynomial 105, [19, 42, 37], ⟨18, true, (244907/500000)⟩⟩, ⟨.polynomial 106, [23, 41, 22], ⟨79, true, (85441/200000)⟩⟩, ⟨.polynomial 107, [44, 42, 22], ⟨89, true, (10943/20000)⟩⟩, ⟨.polynomial 120, [12, 47, 82], ⟨235, true, (70827/125000)⟩⟩, ⟨.polynomial 75, [90, 47, 14], ⟨248, true, (92429/200000)⟩⟩, ⟨.polynomial 76, [31, 88, 44], ⟨249, true, (649029/1000000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (649029/1000000)⟩, ⟨248, true, (92429/200000)⟩, ⟨235, true, (70827/125000)⟩, ⟨89, true, (10943/20000)⟩, ⟨79, true, (85441/200000)⟩, ⟨18, true, (244907/500000)⟩, ⟨59, true, (220873/500000)⟩, ⟨58, true, (38529/62500)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 77, [47, 89, 34], ⟨259, true, (267153/500000)⟩⟩, ⟨.polynomial 4, [32, 90, 28], ⟨279, true, (478303/1000000)⟩⟩, ⟨.polynomial 79, [32, 91, 28], ⟨289, true, (592027/1000000)⟩⟩, ⟨.polynomial 80, [88, 13, 22], ⟨356, true, (521503/1000000)⟩⟩, ⟨.polynomial 108, [89, 44, 22], ⟨359, true, (584213/1000000)⟩⟩, ⟨.polynomial 5, [28, 21, 46], ⟨148, true, (110297/200000)⟩⟩, ⟨.polynomial 109, [28, 22, 30], ⟨468, true, (407457/1000000)⟩⟩, ⟨.polynomial 81, [23, 28, 83], ⟨489, true, (477989/1000000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (477989/1000000)⟩, ⟨468, true, (407457/1000000)⟩, ⟨148, true, (110297/200000)⟩, ⟨359, true, (584213/1000000)⟩, ⟨356, true, (521503/1000000)⟩, ⟨289, true, (592027/1000000)⟩, ⟨279, true, (478303/1000000)⟩, ⟨259, true, (267153/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 6, [28, 52, 49], ⟨158, true, (139593/250000)⟩⟩, ⟨.polynomial 121, [53, 27, 85], ⟨589, true, (237517/500000)⟩⟩, ⟨.polynomial 82, [103, 91, 102, 92, 23], ⟨245, true, (229991/1000000)⟩⟩, ⟨.polynomial 83, [104, 27, 103, 5, 77], ⟨147, true, (27993/100000)⟩⟩, ⟨.polynomial 110, [44, 28, 104, 5, 78], ⟨467, true, (34913/250000)⟩⟩, ⟨.polynomial 84, [105, 5, 13, 29, 79], ⟨479, true, (30601/125000)⟩⟩, ⟨.polynomial 102, [106, 34, 52, 95, 27], ⟨257, true, (21149/100000)⟩⟩, ⟨.polynomial 111, [107, 56, 53, 31, 28], ⟨278, true, (57701/250000)⟩⟩]
def state48 : List Endpoint := [⟨278, true, (57701/250000)⟩, ⟨257, true, (21149/100000)⟩, ⟨479, true, (30601/125000)⟩, ⟨467, true, (34913/250000)⟩, ⟨147, true, (27993/100000)⟩, ⟨245, true, (229991/1000000)⟩, ⟨589, true, (237517/500000)⟩, ⟨158, true, (139593/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 112, [114, 96, 23, 103, 88], ⟨358, true, (59419/500000)⟩⟩, ⟨.polynomial 113, [115, 11, 22, 104, 89], ⟨138, true, (30183/125000)⟩⟩, ⟨.polynomial 86, [116, 10, 21, 105, 90], ⟨389, true, (113613/500000)⟩⟩, ⟨.polynomial 122, [97, 45, 9, 96, 76], ⟨189, true, (78029/500000)⟩⟩, ⟨.polynomial 26, [104, 26, 97, 119, 74, 116, 91], ⟨369, true, (38499/200000)⟩⟩, ⟨.polynomial 114, [23, 46, 107, 123, 56, 117, 85], ⟨36, true, (59207/250000)⟩⟩, ⟨.polynomial 27, [13, 124, 59, 118, 58, 47, 86], ⟨68, true, (111053/500000)⟩⟩, ⟨.polynomial 30, [109, 115, 37, 12, 108, 116, 93], ⟨157, true, (311967/1000000)⟩⟩]
def state49 : List Endpoint := [⟨157, true, (311967/1000000)⟩, ⟨68, true, (111053/500000)⟩, ⟨36, true, (59207/250000)⟩, ⟨369, true, (38499/200000)⟩, ⟨189, true, (78029/500000)⟩, ⟨389, true, (113613/500000)⟩, ⟨138, true, (30183/125000)⟩, ⟨358, true, (59419/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 88, [110, 113, 108, 23, 20, 114, 91], ⟨156, true, (5817/25000)⟩⟩, ⟨.polynomial 35, [130, 110, 117, 124, 37, 80, 94], ⟨47, true, (137667/1000000)⟩⟩, ⟨.polynomial 37, [119, 111, 64, 81, 118, 112, 39], ⟨235, true, (113711/200000)⟩⟩, ⟨.polynomial 40, [131, 111, 123, 62, 129, 113, 101], ⟨256, true, (200469/1000000)⟩⟩, ⟨.polynomial 89, [130, 82, 117, 36, 128, 112, 96], ⟨69, true, (106973/1000000)⟩⟩, ⟨.polynomial 42, [61, 83, 118, 117, 29, 113, 97], ⟨469, true, (10989/40000)⟩⟩, ⟨.polynomial 48, [24, 115, 12, 111, 117, 6, 92], ⟨578, true, (29309/250000)⟩⟩, ⟨.polynomial 49, [14, 56, 38, 115, 129, 6, 106], ⟨168, true, (5447/40000)⟩⟩]
def state50 : List Endpoint := [⟨168, true, (5447/40000)⟩, ⟨578, true, (29309/250000)⟩, ⟨469, true, (10989/40000)⟩, ⟨69, true, (106973/1000000)⟩, ⟨256, true, (200469/1000000)⟩, ⟨235, true, (113711/200000)⟩, ⟨47, true, (137667/1000000)⟩, ⟨156, true, (5817/25000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨168, true, (5447/40000)⟩, ⟨578, true, (29309/250000)⟩, ⟨469, true, (10989/40000)⟩, ⟨69, true, (106973/1000000)⟩, ⟨256, true, (200469/1000000)⟩, ⟨235, true, (113711/200000)⟩, ⟨47, true, (137667/1000000)⟩, ⟨157, true, (311967/1000000)⟩, ⟨68, true, (111053/500000)⟩, ⟨36, true, (59207/250000)⟩, ⟨369, true, (38499/200000)⟩, ⟨189, true, (78029/500000)⟩, ⟨389, true, (113613/500000)⟩, ⟨138, true, (30183/125000)⟩, ⟨358, true, (59419/500000)⟩, ⟨278, true, (57701/250000)⟩, ⟨257, true, (21149/100000)⟩, ⟨479, true, (30601/125000)⟩, ⟨467, true, (34913/250000)⟩, ⟨147, true, (27993/100000)⟩, ⟨245, true, (229991/1000000)⟩, ⟨489, true, (477989/1000000)⟩, ⟨359, true, (584213/1000000)⟩, ⟨356, true, (521503/1000000)⟩, ⟨289, true, (592027/1000000)⟩, ⟨279, true, (478303/1000000)⟩, ⟨248, true, (92429/200000)⟩, ⟨79, true, (85441/200000)⟩, ⟨59, true, (220873/500000)⟩, ⟨34, true, (308009/500000)⟩, ⟨37, true, (348179/1000000)⟩, ⟨27, true, (129863/1000000)⟩, ⟨147, false, (348731/1000000)⟩, ⟨137, true, (297653/1000000)⟩, ⟨478, true, (141629/1000000)⟩, ⟨126, true, (113409/1000000)⟩, ⟨579, true, (53193/200000)⟩, ⟨567, true, (204653/1000000)⟩, ⟨678, true, (63611/500000)⟩, ⟨16, true, (34703/250000)⟩, ⟨57, true, (275067/1000000)⟩, ⟨246, true, (35217/125000)⟩, ⟨236, true, (246889/1000000)⟩, ⟨569, true, (242767/1000000)⟩, ⟨39, true, (53057/100000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 29, 30, 33, 36, 38, 41, 43, 44, 45, 46, 48, 49, 50, 51, 56, 57, 61, 64, 65, 66, 71, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 115, [93, 71, 22, 39, 28, 78, 67], ⟨156, true, (234979/1000000)⟩⟩, ⟨.polynomial 92, [94, 71, 29, 78, 45, 2, 55], ⟨78, true, (228427/1000000)⟩⟩, ⟨.polynomial 56, [82, 72, 74, 79, 50, 3, 56], ⟨178, true, (26323/200000)⟩⟩, ⟨.polynomial 116, [32, 73, 84, 30, 95, 20, 69], ⟨379, true, (228023/1000000)⟩⟩, ⟨.polynomial 58, [9, 74, 83, 28, 20, 16, 54], ⟨237, true, (266119/1000000)⟩⟩, ⟨.polynomial 117, [54, 75, 80, 17, 84, 26, 55], ⟨347, true, (131909/1000000)⟩⟩, ⟨.polynomial 118, [15, 45, 84], ⟨13, true, (2929/6250)⟩⟩, ⟨.polynomial 93, [16, 10, 17], ⟨39, true, (67037/125000)⟩⟩]
def state51 : List Endpoint := [⟨39, true, (67037/125000)⟩, ⟨13, true, (2929/6250)⟩, ⟨347, true, (131909/1000000)⟩, ⟨237, true, (266119/1000000)⟩, ⟨379, true, (228023/1000000)⟩, ⟨178, true, (26323/200000)⟩, ⟨78, true, (228427/1000000)⟩, ⟨156, true, (234979/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 95, [98, 11, 51], ⟨59, true, (22137/50000)⟩⟩, ⟨.polynomial 103, [4, 95, 3], ⟨234, true, (122757/250000)⟩⟩, ⟨.polynomial 60, [5, 26, 89], ⟨235, true, (570609/1000000)⟩⟩, ⟨.polynomial 61, [53, 94, 21], ⟨239, true, (16637/31250)⟩⟩, ⟨.polynomial 62, [99, 98, 44], ⟨127, true, (483183/1000000)⟩⟩, ⟨.polynomial 96, [100, 39, 66], ⟨128, true, (565497/1000000)⟩⟩, ⟨.polynomial 97, [55, 97, 16], ⟨249, true, (649461/1000000)⟩⟩, ⟨.polynomial 64, [19, 98, 58], ⟨259, true, (134059/250000)⟩⟩]
def state52 : List Endpoint := [⟨259, true, (134059/250000)⟩, ⟨249, true, (649461/1000000)⟩, ⟨128, true, (565497/1000000)⟩, ⟨127, true, (483183/1000000)⟩, ⟨239, true, (16637/31250)⟩, ⟨235, true, (570609/1000000)⟩, ⟨234, true, (122757/250000)⟩, ⟨59, true, (22137/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 98, [32, 31, 17], ⟨258, true, (55953/100000)⟩⟩, ⟨.polynomial 67, [96, 13, 53], ⟨359, true, (146747/250000)⟩⟩, ⟨.polynomial 68, [37, 52, 15], ⟨148, true, (276587/500000)⟩⟩, ⟨.polynomial 119, [37, 53, 57], ⟨468, true, (408503/1000000)⟩⟩, ⟨.polynomial 69, [54, 37, 90], ⟨489, true, (479437/1000000)⟩⟩, ⟨.polynomial 70, [28, 22, 18], ⟨158, true, (280409/500000)⟩⟩, ⟨.polynomial 99, [59, 23, 60], ⟨568, true, (449111/1000000)⟩⟩, ⟨.polynomial 71, [24, 59, 93], ⟨589, true, (476201/1000000)⟩⟩]
def state53 : List Endpoint := [⟨589, true, (476201/1000000)⟩, ⟨568, true, (449111/1000000)⟩, ⟨158, true, (280409/500000)⟩, ⟨489, true, (479437/1000000)⟩, ⟨468, true, (408503/1000000)⟩, ⟨148, true, (276587/500000)⟩, ⟨359, true, (146747/250000)⟩, ⟨258, true, (55953/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 100, [14], ⟨123, true, (122757/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [94, 104, 65, 55, 114, 73, 97], ⟨179, true, (122001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [94, 104, 65, 35, 17, 8, 98], ⟨569, true, (12309/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [92, 26, 66, 117, 127, 16, 2], ⟨236, true, (249539/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [93, 27, 67, 118, 127, 48, 115], ⟨246, true, (28193/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [94, 28, 68, 119, 60, 45, 16], ⟨267, true, (196817/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [95, 29, 69, 120, 125, 13, 16], ⟨268, true, (34679/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [96, 30, 70, 121, 123, 45, 44], ⟨368, true, (81737/500000)⟩⟩]
def state54 : List Endpoint := [⟨368, true, (81737/500000)⟩, ⟨268, true, (34679/125000)⟩, ⟨267, true, (196817/1000000)⟩, ⟨246, true, (28193/100000)⟩, ⟨236, true, (249539/1000000)⟩, ⟨569, true, (12309/50000)⟩, ⟨179, true, (122001/1000000)⟩, ⟨123, true, (122757/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [96, 26, 118, 27, 130, 125, 123], ⟨57, true, (275069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [96, 112, 49, 28, 129, 42, 123], ⟨67, true, (33349/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [96, 112, 69, 6, 54, 83, 110], ⟨456, true, (34743/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [97, 113, 70, 7, 60, 31, 9], ⟨679, true, (95213/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [98, 114, 71, 8, 60, 48, 47], ⟨689, true, (5743/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [98, 47, 120, 9, 134, 30, 126], ⟨16, true, (69697/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [99, 48, 121, 10, 53, 115, 108], ⟨678, true, (32057/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [99, 73, 54, 125, 126, 20], ⟨147, true, (70053/250000)⟩⟩]
def state55 : List Endpoint := [⟨147, true, (70053/250000)⟩, ⟨678, true, (32057/250000)⟩, ⟨16, true, (69697/500000)⟩, ⟨689, true, (5743/25000)⟩, ⟨679, true, (95213/500000)⟩, ⟨456, true, (34743/250000)⟩, ⟨67, true, (33349/250000)⟩, ⟨57, true, (275069/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨147, true, (70053/250000)⟩, ⟨678, true, (32057/250000)⟩, ⟨16, true, (69697/500000)⟩, ⟨689, true, (5743/25000)⟩, ⟨679, true, (95213/500000)⟩, ⟨456, true, (34743/250000)⟩, ⟨67, true, (33349/250000)⟩, ⟨57, true, (275069/1000000)⟩, ⟨368, true, (81737/500000)⟩, ⟨268, true, (34679/125000)⟩, ⟨267, true, (196817/1000000)⟩, ⟨246, true, (28193/100000)⟩, ⟨569, true, (12309/50000)⟩, ⟨179, true, (122001/1000000)⟩, ⟨123, true, (122757/250000)⟩, ⟨589, true, (476201/1000000)⟩, ⟨568, true, (449111/1000000)⟩, ⟨158, true, (280409/500000)⟩, ⟨489, true, (479437/1000000)⟩, ⟨468, true, (408503/1000000)⟩, ⟨148, true, (276587/500000)⟩, ⟨258, true, (55953/100000)⟩, ⟨259, true, (134059/250000)⟩, ⟨249, true, (649461/1000000)⟩, ⟨128, true, (565497/1000000)⟩, ⟨127, true, (483183/1000000)⟩, ⟨239, true, (16637/31250)⟩, ⟨234, true, (122757/250000)⟩, ⟨39, true, (67037/125000)⟩, ⟨347, true, (131909/1000000)⟩, ⟨379, true, (228023/1000000)⟩, ⟨178, true, (26323/200000)⟩, ⟨78, true, (228427/1000000)⟩, ⟨156, true, (234979/1000000)⟩, ⟨168, true, (5447/40000)⟩, ⟨578, true, (29309/250000)⟩, ⟨469, true, (10989/40000)⟩, ⟨69, true, (106973/1000000)⟩, ⟨256, true, (200469/1000000)⟩, ⟨47, true, (137667/1000000)⟩, ⟨68, true, (111053/500000)⟩, ⟨36, true, (59207/250000)⟩, ⟨369, true, (38499/200000)⟩, ⟨138, true, (30183/125000)⟩, ⟨278, true, (57701/250000)⟩, ⟨257, true, (21149/100000)⟩, ⟨356, true, (521503/1000000)⟩, ⟨137, true, (297653/1000000)⟩, ⟨478, true, (141629/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨125, true, (36284533687099/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 53, 55, 56, 63, 73, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [64, 48, 44, 90, 11, 19], ⟨467, true, (34969/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [65, 49, 45, 91, 24, 19], ⟨479, true, (245159/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,1, false⟩, [66, 50, 46, 92, 91, 82, 19], ⟨157, true, (2497/8000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [67, 51, 47, 93, 41, 8, 19], ⟨567, true, (206383/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [68, 52, 48, 94, 26, 81, 19], ⟨579, true, (134831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [68, 41, 92, 16, 96, 93], ⟨126, true, (113433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 3, 53, 89, 91, 84, 26], ⟨478, true, (17747/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,3, false⟩, [63, 81, 5, 0, 34, 99, 33], ⟨237, true, (66719/250000)⟩⟩]
def state56 : List Endpoint := [⟨237, true, (66719/250000)⟩, ⟨478, true, (17747/125000)⟩, ⟨126, true, (113433/1000000)⟩, ⟨579, true, (134831/500000)⟩, ⟨567, true, (206383/1000000)⟩, ⟨157, true, (2497/8000)⟩, ⟨479, true, (245159/1000000)⟩, ⟨467, true, (34969/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [64, 82, 6, 1, 94, 51, 60], ⟨137, true, (59899/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [65, 83, 7, 2, 66, 58], ⟨147, false, (348281/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,2, false⟩, [64, 84, 5, 45, 112, 109, 108], ⟨27, true, (25991/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 85, 6, 46, 108, 107, 39], ⟨37, true, (349991/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 86, 7, 47, 58, 20, 54], ⟨367, true, (113041/500000)⟩⟩, ⟨.polynomial 104, [1, 52, 42], ⟨34, true, (619567/1000000)⟩⟩, ⟨.polynomial 0, [55, 16, 96], ⟨13, true, (234611/500000)⟩⟩, ⟨.polynomial 73, [22, 47, 50], ⟨58, true, (155183/250000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (155183/250000)⟩, ⟨13, true, (234611/500000)⟩, ⟨34, true, (619567/1000000)⟩, ⟨367, true, (113041/500000)⟩, ⟨37, true, (349991/1000000)⟩, ⟨27, true, (25991/200000)⟩, ⟨147, false, (348281/1000000)⟩, ⟨137, true, (59899/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [110, 53, 28], ⟨59, true, (446153/1000000)⟩⟩, ⟨.polynomial 105, [19, 57, 51], ⟨18, true, (19907/40000)⟩⟩, ⟨.polynomial 106, [24, 55, 22], ⟨79, true, (86159/200000)⟩⟩, ⟨.polynomial 107, [59, 56, 22], ⟨89, true, (558799/1000000)⟩⟩, ⟨.polynomial 120, [12, 65, 103], ⟨235, true, (285683/500000)⟩⟩, ⟨.polynomial 75, [111, 65, 14], ⟨248, true, (23289/50000)⟩⟩, ⟨.polynomial 76, [33, 109, 58], ⟨249, true, (129931/200000)⟩⟩, ⟨.polynomial 4, [33, 110, 27], ⟨279, true, (480243/1000000)⟩⟩]
def state58 : List Endpoint := [⟨279, true, (480243/1000000)⟩, ⟨249, true, (129931/200000)⟩, ⟨248, true, (23289/50000)⟩, ⟨235, true, (285683/500000)⟩, ⟨89, true, (558799/1000000)⟩, ⟨79, true, (86159/200000)⟩, ⟨18, true, (19907/40000)⟩, ⟨59, true, (446153/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨279, true, (480243/1000000)⟩, ⟨249, true, (129931/200000)⟩, ⟨248, true, (23289/50000)⟩, ⟨235, true, (285683/500000)⟩, ⟨89, true, (558799/1000000)⟩, ⟨79, true, (86159/200000)⟩, ⟨18, true, (19907/40000)⟩, ⟨59, true, (446153/1000000)⟩, ⟨58, true, (155183/250000)⟩, ⟨13, true, (234611/500000)⟩, ⟨34, true, (619567/1000000)⟩, ⟨367, true, (113041/500000)⟩, ⟨27, true, (25991/200000)⟩, ⟨147, false, (348281/1000000)⟩, ⟨137, true, (59899/200000)⟩, ⟨478, true, (17747/125000)⟩, ⟨126, true, (113433/1000000)⟩, ⟨579, true, (134831/500000)⟩, ⟨567, true, (206383/1000000)⟩, ⟨157, true, (2497/8000)⟩, ⟨479, true, (245159/1000000)⟩, ⟨467, true, (34969/250000)⟩, ⟨147, true, (70053/250000)⟩, ⟨678, true, (32057/250000)⟩, ⟨16, true, (69697/500000)⟩, ⟨689, true, (5743/25000)⟩, ⟨57, true, (275069/1000000)⟩, ⟨268, true, (34679/125000)⟩, ⟨246, true, (28193/100000)⟩, ⟨569, true, (12309/50000)⟩, ⟨179, true, (122001/1000000)⟩, ⟨123, true, (122757/250000)⟩, ⟨258, true, (55953/100000)⟩, ⟨128, true, (565497/1000000)⟩, ⟨127, true, (483183/1000000)⟩, ⟨39, true, (67037/125000)⟩, ⟨347, true, (131909/1000000)⟩, ⟨379, true, (228023/1000000)⟩, ⟨178, true, (26323/200000)⟩, ⟨156, true, (234979/1000000)⟩, ⟨578, true, (29309/250000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 33, 35, 36, 37, 38, 45, 48, 49, 52, 53, 54, 55, 57, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 79, [27, 79, 25], ⟨289, true, (75019/125000)⟩⟩, ⟨.polynomial 80, [76, 12, 19], ⟨356, true, (105093/200000)⟩⟩, ⟨.polynomial 108, [77, 39, 19], ⟨359, true, (118137/200000)⟩⟩, ⟨.polynomial 5, [25, 18, 41], ⟨148, true, (553803/1000000)⟩⟩, ⟨.polynomial 109, [25, 19, 27], ⟨468, true, (2563/6250)⟩⟩, ⟨.polynomial 81, [20, 25, 71], ⟨489, true, (96027/200000)⟩⟩, ⟨.polynomial 6, [25, 46, 44], ⟨158, true, (35061/62500)⟩⟩, ⟨.polynomial 121, [47, 24, 73], ⟨589, true, (239949/500000)⟩⟩]
def state59 : List Endpoint := [⟨589, true, (239949/500000)⟩, ⟨158, true, (35061/62500)⟩, ⟨489, true, (96027/200000)⟩, ⟨468, true, (2563/6250)⟩, ⟨148, true, (553803/1000000)⟩, ⟨359, true, (118137/200000)⟩, ⟨356, true, (105093/200000)⟩, ⟨289, true, (75019/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 82, [90, 79, 89, 80, 21], ⟨245, true, (14393/62500)⟩⟩, ⟨.polynomial 83, [91, 24, 90, 5, 65], ⟨147, true, (280777/1000000)⟩⟩, ⟨.polynomial 110, [38, 25, 91, 5, 66], ⟨467, true, (28063/200000)⟩⟩, ⟨.polynomial 84, [92, 5, 12, 26, 67], ⟨479, true, (24573/100000)⟩⟩, ⟨.polynomial 111, [93, 50, 46, 27, 25], ⟨278, true, (232113/1000000)⟩⟩, ⟨.polynomial 112, [99, 83, 21, 90, 75], ⟨358, true, (59731/500000)⟩⟩, ⟨.polynomial 113, [100, 10, 20, 91, 76], ⟨138, true, (3802/15625)⟩⟩, ⟨.polynomial 86, [101, 9, 19, 92, 77], ⟨389, true, (229591/1000000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (229591/1000000)⟩, ⟨138, true, (3802/15625)⟩, ⟨358, true, (59731/500000)⟩, ⟨278, true, (232113/1000000)⟩, ⟨479, true, (24573/100000)⟩, ⟨467, true, (28063/200000)⟩, ⟨147, true, (280777/1000000)⟩, ⟨245, true, (14393/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 122, [84, 41, 8, 83, 63], ⟨189, true, (79117/500000)⟩⟩, ⟨.polynomial 26, [91, 24, 84, 104, 61, 101, 78], ⟨369, true, (48279/250000)⟩⟩, ⟨.polynomial 114, [21, 42, 94, 108, 49, 102, 72], ⟨36, true, (119413/500000)⟩⟩, ⟨.polynomial 27, [12, 109, 52, 103, 51, 43, 73], ⟨68, true, (224951/1000000)⟩⟩, ⟨.polynomial 30, [96, 101, 34, 11, 95, 102, 80], ⟨157, true, (39093/125000)⟩⟩, ⟨.polynomial 40, [113, 95, 105, 52, 111, 97, 85], ⟨256, true, (100713/500000)⟩⟩, ⟨.polynomial 89, [112, 66, 101, 31, 110, 96, 80], ⟨69, true, (107591/1000000)⟩⟩, ⟨.polynomial 42, [51, 67, 102, 101, 24, 97, 81], ⟨469, true, (68717/250000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (68717/250000)⟩, ⟨69, true, (107591/1000000)⟩, ⟨256, true, (100713/500000)⟩, ⟨157, true, (39093/125000)⟩, ⟨68, true, (224951/1000000)⟩, ⟨36, true, (119413/500000)⟩, ⟨369, true, (48279/250000)⟩, ⟨189, true, (79117/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 123, [118, 95, 111, 105, 116, 60, 83], ⟨47, true, (68849/500000)⟩⟩, ⟨.polynomial 48, [21, 100, 10, 96, 102, 4, 77], ⟨578, true, (58881/500000)⟩⟩, ⟨.polynomial 49, [12, 50, 34, 100, 112, 65, 91], ⟨168, true, (3433/25000)⟩⟩, ⟨.polynomial 115, [114, 94, 24, 51, 34, 101, 90], ⟨156, true, (237013/1000000)⟩⟩, ⟨.polynomial 51, [19, 66, 99, 61, 109, 21, 77], ⟨257, true, (106261/500000)⟩⟩, ⟨.polynomial 92, [116, 95, 36, 102, 64, 3, 79], ⟨78, true, (115119/500000)⟩⟩, ⟨.polynomial 56, [106, 96, 98, 103, 74, 4, 80], ⟨178, true, (26349/200000)⟩⟩, ⟨.polynomial 116, [41, 97, 108, 36, 117, 19, 93], ⟨379, true, (229351/1000000)⟩⟩]
def state62 : List Endpoint := [⟨379, true, (229351/1000000)⟩, ⟨178, true, (26349/200000)⟩, ⟨78, true, (115119/500000)⟩, ⟨257, true, (106261/500000)⟩, ⟨156, true, (237013/1000000)⟩, ⟨168, true, (3433/25000)⟩, ⟨578, true, (58881/500000)⟩, ⟨47, true, (68849/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 58, [35, 98, 107, 31, 3, 16, 78], ⟨237, true, (269111/1000000)⟩⟩, ⟨.polynomial 124, [24, 99, 104, 32, 114, 25, 81], ⟨257, true, (213169/1000000)⟩⟩, ⟨.polynomial 117, [79, 100, 105, 18, 109, 28, 80], ⟨347, true, (1061/8000)⟩⟩, ⟨.polynomial 118, [16, 59, 109], ⟨13, true, (23561/50000)⟩⟩, ⟨.polynomial 93, [17, 13, 18], ⟨39, true, (539533/1000000)⟩⟩, ⟨.polynomial 95, [121, 14, 66], ⟨59, true, (446771/1000000)⟩⟩, ⟨.polynomial 125, [64, 8, 12], ⟨58, true, (623069/1000000)⟩⟩, ⟨.polynomial 103, [6, 120, 4], ⟨234, true, (30921/62500)⟩⟩]
def state63 : List Endpoint := [⟨234, true, (30921/62500)⟩, ⟨58, true, (623069/1000000)⟩, ⟨59, true, (446771/1000000)⟩, ⟨39, true, (539533/1000000)⟩, ⟨13, true, (23561/50000)⟩, ⟨347, true, (1061/8000)⟩, ⟨257, true, (213169/1000000)⟩, ⟨237, true, (269111/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨234, true, (30921/62500)⟩, ⟨58, true, (623069/1000000)⟩, ⟨59, true, (446771/1000000)⟩, ⟨39, true, (539533/1000000)⟩, ⟨13, true, (23561/50000)⟩, ⟨347, true, (1061/8000)⟩, ⟨257, true, (213169/1000000)⟩, ⟨237, true, (269111/1000000)⟩, ⟨379, true, (229351/1000000)⟩, ⟨178, true, (26349/200000)⟩, ⟨156, true, (237013/1000000)⟩, ⟨168, true, (3433/25000)⟩, ⟨578, true, (58881/500000)⟩, ⟨47, true, (68849/500000)⟩, ⟨469, true, (68717/250000)⟩, ⟨69, true, (107591/1000000)⟩, ⟨256, true, (100713/500000)⟩, ⟨157, true, (39093/125000)⟩, ⟨68, true, (224951/1000000)⟩, ⟨36, true, (119413/500000)⟩, ⟨369, true, (48279/250000)⟩, ⟨189, true, (79117/500000)⟩, ⟨389, true, (229591/1000000)⟩, ⟨138, true, (3802/15625)⟩, ⟨358, true, (59731/500000)⟩, ⟨278, true, (232113/1000000)⟩, ⟨479, true, (24573/100000)⟩, ⟨467, true, (28063/200000)⟩, ⟨147, true, (280777/1000000)⟩, ⟨245, true, (14393/62500)⟩, ⟨356, true, (105093/200000)⟩, ⟨289, true, (75019/125000)⟩, ⟨279, true, (480243/1000000)⟩, ⟨248, true, (23289/50000)⟩, ⟨367, true, (113041/500000)⟩, ⟨27, true, (25991/200000)⟩, ⟨147, false, (348281/1000000)⟩, ⟨137, true, (59899/200000)⟩, ⟨478, true, (17747/125000)⟩, ⟨126, true, (113433/1000000)⟩, ⟨579, true, (134831/500000)⟩, ⟨567, true, (206383/1000000)⟩, ⟨678, true, (32057/250000)⟩, ⟨16, true, (69697/500000)⟩, ⟨246, true, (28193/100000)⟩, ⟨569, true, (12309/50000)⟩, ⟨179, true, (122001/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 38, 39, 40, 42, 51, 52, 53, 54, 55, 56, 57, 58, 63, 64, 68, 69, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 60, [7, 6, 81], ⟨235, true, (7191/12500)⟩⟩, ⟨.polynomial 62, [89, 88, 37], ⟨127, true, (483633/1000000)⟩⟩, ⟨.polynomial 96, [90, 35, 57], ⟨128, true, (142283/250000)⟩⟩, ⟨.polynomial 97, [47, 88, 17], ⟨249, true, (324899/500000)⟩⟩, ⟨.polynomial 64, [20, 89, 49], ⟨259, true, (270303/500000)⟩⟩, ⟨.polynomial 98, [11, 30, 17], ⟨258, true, (140761/250000)⟩⟩, ⟨.polynomial 67, [87, 14, 46], ⟨359, true, (592013/1000000)⟩⟩, ⟨.polynomial 68, [35, 45, 16], ⟨148, true, (277249/500000)⟩⟩]
def state64 : List Endpoint := [⟨148, true, (277249/500000)⟩, ⟨359, true, (592013/1000000)⟩, ⟨258, true, (140761/250000)⟩, ⟨259, true, (270303/500000)⟩, ⟨249, true, (324899/500000)⟩, ⟨128, true, (142283/250000)⟩, ⟨127, true, (483633/1000000)⟩, ⟨235, true, (7191/12500)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 119, [35, 46, 50], ⟨468, true, (410519/1000000)⟩⟩, ⟨.polynomial 69, [47, 35, 81], ⟨489, true, (240353/500000)⟩⟩, ⟨.polynomial 70, [27, 22, 19], ⟨158, true, (562251/1000000)⟩⟩, ⟨.polynomial 99, [52, 23, 53], ⟨568, true, (452373/1000000)⟩⟩, ⟨.polynomial 71, [24, 52, 84], ⟨589, true, (60053/125000)⟩⟩, ⟨.polynomial 100, [13], ⟨123, true, (30921/62500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [84, 94, 57, 33, 16, 7, 88], ⟨569, true, (49649/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [82, 25, 58, 105, 115, 14, 1], ⟨236, true, (251469/1000000)⟩⟩]
def state65 : List Endpoint := [⟨236, true, (251469/1000000)⟩, ⟨569, true, (49649/200000)⟩, ⟨123, true, (30921/62500)⟩, ⟨589, true, (60053/125000)⟩, ⟨568, true, (452373/1000000)⟩, ⟨158, true, (562251/1000000)⟩, ⟨489, true, (240353/500000)⟩, ⟨468, true, (410519/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [83, 26, 59, 106, 115, 45, 104], ⟨246, true, (14101/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [84, 27, 60, 107, 52, 23, 15], ⟨267, true, (197367/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [85, 28, 61, 108, 113, 12, 15], ⟨268, true, (279071/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [86, 29, 62, 109, 111, 43, 42], ⟨368, true, (82143/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [85, 101, 26, 27, 116, 39, 110], ⟨67, true, (67141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [85, 101, 60, 5, 50, 72, 99], ⟨456, true, (69507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [86, 102, 61, 6, 54, 30, 68], ⟨679, true, (190931/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [87, 103, 62, 7, 54, 45, 44], ⟨689, true, (232769/1000000)⟩⟩]
def state66 : List Endpoint := [⟨689, true, (232769/1000000)⟩, ⟨679, true, (190931/1000000)⟩, ⟨456, true, (69507/500000)⟩, ⟨67, true, (67141/500000)⟩, ⟨368, true, (82143/500000)⟩, ⟨268, true, (279071/1000000)⟩, ⟨267, true, (197367/1000000)⟩, ⟨246, true, (14101/50000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [87, 44, 109, 8, 121, 28, 113], ⟨16, true, (139713/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [88, 45, 110, 9, 50, 104, 97], ⟨678, true, (128677/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [88, 64, 51, 113, 114, 18], ⟨147, true, (280893/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [89, 65, 52, 114, 10, 18], ⟨467, true, (140411/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [90, 66, 53, 115, 24, 18], ⟨479, true, (122931/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [91, 67, 54, 116, 45, 7, 17], ⟨567, true, (103617/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [92, 68, 55, 117, 25, 105, 17], ⟨579, true, (271757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [92, 45, 116, 14, 119, 117], ⟨126, true, (28361/250000)⟩⟩]
def state67 : List Endpoint := [⟨126, true, (28361/250000)⟩, ⟨579, true, (271757/1000000)⟩, ⟨567, true, (103617/500000)⟩, ⟨479, true, (122931/500000)⟩, ⟨467, true, (140411/1000000)⟩, ⟨147, true, (280893/1000000)⟩, ⟨678, true, (128677/1000000)⟩, ⟨16, true, (139713/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨126, true, (28361/250000)⟩, ⟨579, true, (271757/1000000)⟩, ⟨567, true, (103617/500000)⟩, ⟨479, true, (122931/500000)⟩, ⟨467, true, (140411/1000000)⟩, ⟨147, true, (280893/1000000)⟩, ⟨678, true, (128677/1000000)⟩, ⟨16, true, (139713/1000000)⟩, ⟨689, true, (232769/1000000)⟩, ⟨679, true, (190931/1000000)⟩, ⟨67, true, (67141/500000)⟩, ⟨368, true, (82143/500000)⟩, ⟨268, true, (279071/1000000)⟩, ⟨267, true, (197367/1000000)⟩, ⟨246, true, (14101/50000)⟩, ⟨569, true, (49649/200000)⟩, ⟨123, true, (30921/62500)⟩, ⟨158, true, (562251/1000000)⟩, ⟨148, true, (277249/500000)⟩, ⟨258, true, (140761/250000)⟩, ⟨128, true, (142283/250000)⟩, ⟨235, true, (7191/12500)⟩, ⟨234, true, (30921/62500)⟩, ⟨58, true, (623069/1000000)⟩, ⟨39, true, (539533/1000000)⟩, ⟨347, true, (1061/8000)⟩, ⟨379, true, (229351/1000000)⟩, ⟨178, true, (26349/200000)⟩, ⟨156, true, (237013/1000000)⟩, ⟨168, true, (3433/25000)⟩, ⟨578, true, (58881/500000)⟩, ⟨47, true, (68849/500000)⟩, ⟨469, true, (68717/250000)⟩, ⟨69, true, (107591/1000000)⟩, ⟨157, true, (39093/125000)⟩, ⟨68, true, (224951/1000000)⟩, ⟨36, true, (119413/500000)⟩, ⟨369, true, (48279/250000)⟩, ⟨138, true, (3802/15625)⟩, ⟨278, true, (232113/1000000)⟩, ⟨356, true, (105093/200000)⟩, ⟨367, true, (113041/500000)⟩, ⟨137, true, (59899/200000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 21, 24, 26, 29, 31, 32, 33, 35, 37, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 57, 62, 66, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [53, 4, 41, 25, 96, 95, 92], ⟨27, true, (5209/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 35, 43, 78, 80, 73, 19], ⟨478, true, (142117/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [46, 4, 43, 79, 48, 72, 71], ⟨179, true, (122029/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [53, 71, 6, 1, 83, 41, 49], ⟨137, true, (150183/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [54, 72, 7, 2, 55, 47], ⟨147, false, (348099/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [53, 73, 6, 35, 94, 93, 29], ⟨37, true, (175473/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 74, 7, 36, 46, 17, 43], ⟨367, true, (227381/1000000)⟩⟩, ⟨.polynomial 104, [1, 38, 32], ⟨34, true, (621269/1000000)⟩⟩]
def state68 : List Endpoint := [⟨34, true, (621269/1000000)⟩, ⟨367, true, (227381/1000000)⟩, ⟨37, true, (175473/500000)⟩, ⟨147, false, (348099/1000000)⟩, ⟨137, true, (150183/500000)⟩, ⟨179, true, (122029/1000000)⟩, ⟨478, true, (142117/1000000)⟩, ⟨27, true, (5209/40000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 0, [44, 15, 84], ⟨13, true, (471539/1000000)⟩⟩, ⟨.polynomial 74, [95, 42, 24], ⟨59, true, (112209/250000)⟩⟩, ⟨.polynomial 105, [17, 45, 39], ⟨18, true, (15687/31250)⟩⟩, ⟨.polynomial 106, [21, 44, 20], ⟨79, true, (108201/250000)⟩⟩, ⟨.polynomial 107, [47, 45, 20], ⟨89, true, (565311/1000000)⟩⟩, ⟨.polynomial 75, [96, 52, 11], ⟨248, true, (46723/100000)⟩⟩, ⟨.polynomial 76, [28, 95, 46], ⟨249, true, (20309/31250)⟩⟩, ⟨.polynomial 4, [28, 96, 24], ⟨279, true, (240649/500000)⟩⟩]
def state69 : List Endpoint := [⟨279, true, (240649/500000)⟩, ⟨249, true, (20309/31250)⟩, ⟨248, true, (46723/100000)⟩, ⟨89, true, (565311/1000000)⟩, ⟨79, true, (108201/250000)⟩, ⟨18, true, (15687/31250)⟩, ⟨59, true, (112209/250000)⟩, ⟨13, true, (471539/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 79, [28, 97, 24], ⟨289, true, (15121/25000)⟩⟩, ⟨.polynomial 80, [94, 10, 19], ⟨356, true, (105523/200000)⟩⟩, ⟨.polynomial 108, [95, 44, 19], ⟨359, true, (148527/250000)⟩⟩, ⟨.polynomial 5, [24, 17, 46], ⟨148, true, (110951/200000)⟩⟩, ⟨.polynomial 109, [24, 18, 26], ⟨468, true, (82241/200000)⟩⟩, ⟨.polynomial 81, [19, 24, 89], ⟨489, true, (480979/1000000)⟩⟩, ⟨.polynomial 121, [52, 23, 90], ⟨589, true, (482519/1000000)⟩⟩, ⟨.polynomial 82, [107, 96, 106, 97, 18], ⟨245, true, (28801/125000)⟩⟩]
def state70 : List Endpoint := [⟨245, true, (28801/125000)⟩, ⟨589, true, (482519/1000000)⟩, ⟨489, true, (480979/1000000)⟩, ⟨468, true, (82241/200000)⟩, ⟨148, true, (110951/200000)⟩, ⟨359, true, (148527/250000)⟩, ⟨356, true, (105523/200000)⟩, ⟨289, true, (15121/25000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 83, [108, 22, 107, 4, 82], ⟨147, true, (281123/1000000)⟩⟩, ⟨.polynomial 110, [39, 23, 108, 4, 83], ⟨467, true, (140597/1000000)⟩⟩, ⟨.polynomial 84, [109, 4, 11, 24, 84], ⟨479, true, (49219/200000)⟩⟩, ⟨.polynomial 112, [115, 99, 50, 106, 91], ⟨358, true, (29951/250000)⟩⟩, ⟨.polynomial 113, [116, 8, 17, 107, 92], ⟨138, true, (244251/1000000)⟩⟩, ⟨.polynomial 86, [117, 7, 16, 108, 93], ⟨389, true, (57701/250000)⟩⟩, ⟨.polynomial 122, [100, 38, 7, 99, 79], ⟨189, true, (79749/500000)⟩⟩, ⟨.polynomial 26, [107, 21, 100, 120, 77, 117, 94], ⟨369, true, (96747/500000)⟩⟩]
def state71 : List Endpoint := [⟨369, true, (96747/500000)⟩, ⟨189, true, (79749/500000)⟩, ⟨389, true, (57701/250000)⟩, ⟨138, true, (244251/1000000)⟩, ⟨358, true, (29951/250000)⟩, ⟨479, true, (49219/200000)⟩, ⟨467, true, (140597/1000000)⟩, ⟨147, true, (281123/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 114, [53, 39, 110, 124, 48, 118, 88], ⟨36, true, (60037/250000)⟩⟩, ⟨.polynomial 27, [50, 125, 53, 119, 52, 40, 89], ⟨68, true, (226337/1000000)⟩⟩, ⟨.polynomial 30, [112, 117, 30, 10, 111, 118, 96], ⟨157, true, (313103/1000000)⟩⟩, ⟨.polynomial 40, [129, 111, 121, 51, 127, 113, 101], ⟨256, true, (50487/250000)⟩⟩, ⟨.polynomial 89, [128, 82, 117, 27, 126, 112, 96], ⟨69, true, (53959/500000)⟩⟩, ⟨.polynomial 42, [51, 83, 118, 117, 22, 113, 97], ⟨469, true, (137463/500000)⟩⟩, ⟨.polynomial 123, [134, 111, 127, 121, 132, 63, 99], ⟨47, true, (4309/31250)⟩⟩, ⟨.polynomial 48, [19, 116, 10, 112, 118, 4, 93], ⟨578, true, (117999/1000000)⟩⟩]
def state72 : List Endpoint := [⟨578, true, (117999/1000000)⟩, ⟨47, true, (4309/31250)⟩, ⟨469, true, (137463/500000)⟩, ⟨69, true, (53959/500000)⟩, ⟨256, true, (50487/250000)⟩, ⟨157, true, (313103/1000000)⟩, ⟨68, true, (226337/1000000)⟩, ⟨36, true, (60037/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨578, true, (117999/1000000)⟩, ⟨47, true, (4309/31250)⟩, ⟨469, true, (137463/500000)⟩, ⟨69, true, (53959/500000)⟩, ⟨256, true, (50487/250000)⟩, ⟨157, true, (313103/1000000)⟩, ⟨68, true, (226337/1000000)⟩, ⟨36, true, (60037/250000)⟩, ⟨369, true, (96747/500000)⟩, ⟨189, true, (79749/500000)⟩, ⟨389, true, (57701/250000)⟩, ⟨138, true, (244251/1000000)⟩, ⟨358, true, (29951/250000)⟩, ⟨479, true, (49219/200000)⟩, ⟨467, true, (140597/1000000)⟩, ⟨147, true, (281123/1000000)⟩, ⟨245, true, (28801/125000)⟩, ⟨589, true, (482519/1000000)⟩, ⟨489, true, (480979/1000000)⟩, ⟨359, true, (148527/250000)⟩, ⟨356, true, (105523/200000)⟩, ⟨289, true, (15121/25000)⟩, ⟨279, true, (240649/500000)⟩, ⟨248, true, (46723/100000)⟩, ⟨79, true, (108201/250000)⟩, ⟨59, true, (112209/250000)⟩, ⟨34, true, (621269/1000000)⟩, ⟨367, true, (227381/1000000)⟩, ⟨147, false, (348099/1000000)⟩, ⟨137, true, (150183/500000)⟩, ⟨179, true, (122029/1000000)⟩, ⟨478, true, (142117/1000000)⟩, ⟨27, true, (5209/40000)⟩, ⟨126, true, (28361/250000)⟩, ⟨579, true, (271757/1000000)⟩, ⟨567, true, (103617/500000)⟩, ⟨678, true, (128677/1000000)⟩, ⟨16, true, (139713/1000000)⟩, ⟨246, true, (14101/50000)⟩, ⟨569, true, (49649/200000)⟩, ⟨123, true, (30921/62500)⟩, ⟨158, true, (562251/1000000)⟩, ⟨128, true, (142283/250000)⟩, ⟨235, true, (7191/12500)⟩, ⟨234, true, (30921/62500)⟩, ⟨58, true, (623069/1000000)⟩, ⟨39, true, (539533/1000000)⟩, ⟨178, true, (26349/200000)⟩, ⟨156, true, (237013/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (12526359751/63001000000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 28, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 46, 47, 54, 55, 56, 57, 60, 61, 62, 63, 64, 67, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 49, [12, 37, 45, 82, 94, 48, 73], ⟨168, true, (3453/25000)⟩⟩, ⟨.polynomial 115, [96, 76, 20, 38, 26, 83, 72], ⟨156, true, (238141/1000000)⟩⟩, ⟨.polynomial 51, [18, 49, 81, 44, 91, 43, 59], ⟨257, true, (213313/1000000)⟩⟩, ⟨.polynomial 92, [98, 77, 28, 84, 49, 3, 61], ⟨78, true, (46249/200000)⟩⟩, ⟨.polynomial 55, [48, 51, 94, 85, 44, 35, 64], ⟨278, true, (232983/1000000)⟩⟩, ⟨.polynomial 56, [89, 79, 81, 86, 57, 5, 63], ⟨178, true, (131803/1000000)⟩⟩, ⟨.polynomial 116, [32, 80, 91, 30, 100, 19, 76], ⟨379, true, (230007/1000000)⟩⟩, ⟨.polynomial 58, [50, 81, 90, 28, 4, 17, 61], ⟨237, true, (271227/1000000)⟩⟩]
def state73 : List Endpoint := [⟨237, true, (271227/1000000)⟩, ⟨379, true, (230007/1000000)⟩, ⟨178, true, (131803/1000000)⟩, ⟨278, true, (232983/1000000)⟩, ⟨78, true, (46249/200000)⟩, ⟨257, true, (213313/1000000)⟩, ⟨156, true, (238141/1000000)⟩, ⟨168, true, (3453/25000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 124, [24, 82, 87, 29, 97, 25, 64], ⟨257, true, (107189/500000)⟩⟩, ⟨.polynomial 117, [62, 83, 88, 19, 92, 27, 63], ⟨347, true, (132951/1000000)⟩⟩, ⟨.polynomial 118, [17, 47, 92], ⟨13, true, (472861/1000000)⟩⟩, ⟨.polynomial 93, [18, 14, 19], ⟨39, true, (13539/25000)⟩⟩, ⟨.polynomial 95, [104, 15, 51], ⟨59, true, (449163/1000000)⟩⟩, ⟨.polynomial 103, [5, 102, 3], ⟨234, true, (248589/500000)⟩⟩, ⟨.polynomial 60, [6, 5, 97], ⟨235, true, (115721/200000)⟩⟩, ⟨.polynomial 62, [105, 104, 43], ⟨127, true, (96763/200000)⟩⟩]
def state74 : List Endpoint := [⟨127, true, (96763/200000)⟩, ⟨235, true, (115721/200000)⟩, ⟨234, true, (248589/500000)⟩, ⟨59, true, (449163/1000000)⟩, ⟨39, true, (13539/25000)⟩, ⟨13, true, (472861/1000000)⟩, ⟨347, true, (132951/1000000)⟩, ⟨257, true, (107189/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 96, [106, 39, 73], ⟨128, true, (285291/500000)⟩⟩, ⟨.polynomial 97, [55, 104, 19], ⟨249, true, (324973/500000)⟩⟩, ⟨.polynomial 64, [22, 105, 57], ⟨259, true, (543193/1000000)⟩⟩, ⟨.polynomial 98, [10, 14, 19], ⟨258, true, (7067/12500)⟩⟩, ⟨.polynomial 67, [103, 13, 54], ⟨359, true, (148691/250000)⟩⟩, ⟨.polynomial 68, [36, 52, 15], ⟨148, true, (555043/1000000)⟩⟩, ⟨.polynomial 119, [36, 53, 58], ⟨468, true, (411391/1000000)⟩⟩, ⟨.polynomial 69, [54, 36, 97], ⟨489, true, (120303/250000)⟩⟩]
def state75 : List Endpoint := [⟨489, true, (120303/250000)⟩, ⟨468, true, (411391/1000000)⟩, ⟨148, true, (555043/1000000)⟩, ⟨359, true, (148691/250000)⟩, ⟨258, true, (7067/12500)⟩, ⟨259, true, (543193/1000000)⟩, ⟨249, true, (324973/500000)⟩, ⟨128, true, (285291/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 70, [29, 24, 18], ⟨158, true, (112581/200000)⟩⟩, ⟨.polynomial 99, [60, 25, 61], ⟨568, true, (45391/100000)⟩⟩, ⟨.polynomial 71, [26, 60, 100], ⟨589, true, (120689/250000)⟩⟩, ⟨.polynomial 100, [13], ⟨123, true, (248589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [100, 110, 65, 35, 15, 7, 104], ⟨569, true, (49881/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [98, 27, 66, 121, 131, 14, 1], ⟨236, true, (1011/4000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [99, 28, 67, 122, 131, 46, 120], ⟨246, true, (14103/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [100, 29, 68, 123, 63, 22, 15], ⟨267, true, (24733/125000)⟩⟩]
def state76 : List Endpoint := [⟨267, true, (24733/125000)⟩, ⟨246, true, (14103/50000)⟩, ⟨236, true, (1011/4000)⟩, ⟨569, true, (49881/200000)⟩, ⟨123, true, (248589/500000)⟩, ⟨589, true, (120689/250000)⟩, ⟨568, true, (45391/100000)⟩, ⟨158, true, (112581/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [101, 30, 69, 124, 129, 12, 15], ⟨268, true, (139989/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 3,8, false⟩, [102, 31, 70, 125, 127, 45, 44], ⟨368, true, (41179/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 7, 0,5, true⟩, [102, 24, 123, 26, 134, 129, 127], ⟨57, true, (27507/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [102, 118, 26, 27, 133, 42, 127], ⟨67, true, (134893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [102, 118, 69, 6, 52, 89, 116], ⟨456, true, (139031/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [103, 119, 70, 7, 59, 30, 67], ⟨679, true, (95607/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [104, 120, 71, 8, 59, 48, 47], ⟨689, true, (58627/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [104, 47, 126, 9, 138, 28, 130], ⟨16, true, (27983/200000)⟩⟩]
def state77 : List Endpoint := [⟨16, true, (27983/200000)⟩, ⟨689, true, (58627/250000)⟩, ⟨679, true, (95607/500000)⟩, ⟨456, true, (139031/1000000)⟩, ⟨67, true, (134893/1000000)⟩, ⟨57, true, (27507/100000)⟩, ⟨368, true, (41179/250000)⟩, ⟨268, true, (139989/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨16, true, (27983/200000)⟩, ⟨689, true, (58627/250000)⟩, ⟨679, true, (95607/500000)⟩, ⟨456, true, (139031/1000000)⟩, ⟨67, true, (134893/1000000)⟩, ⟨57, true, (27507/100000)⟩, ⟨368, true, (41179/250000)⟩, ⟨268, true, (139989/500000)⟩, ⟨267, true, (24733/125000)⟩, ⟨246, true, (14103/50000)⟩, ⟨236, true, (1011/4000)⟩, ⟨569, true, (49881/200000)⟩, ⟨123, true, (248589/500000)⟩, ⟨589, true, (120689/250000)⟩, ⟨568, true, (45391/100000)⟩, ⟨158, true, (112581/200000)⟩, ⟨489, true, (120303/250000)⟩, ⟨468, true, (411391/1000000)⟩, ⟨148, true, (555043/1000000)⟩, ⟨258, true, (7067/12500)⟩, ⟨259, true, (543193/1000000)⟩, ⟨249, true, (324973/500000)⟩, ⟨128, true, (285291/500000)⟩, ⟨235, true, (115721/200000)⟩, ⟨234, true, (248589/500000)⟩, ⟨39, true, (13539/25000)⟩, ⟨347, true, (132951/1000000)⟩, ⟨257, true, (107189/500000)⟩, ⟨379, true, (230007/1000000)⟩, ⟨178, true, (131803/1000000)⟩, ⟨278, true, (232983/1000000)⟩, ⟨78, true, (46249/200000)⟩, ⟨156, true, (238141/1000000)⟩, ⟨168, true, (3453/25000)⟩, ⟨578, true, (117999/1000000)⟩, ⟨47, true, (4309/31250)⟩, ⟨469, true, (137463/500000)⟩, ⟨69, true, (53959/500000)⟩, ⟨256, true, (50487/250000)⟩, ⟨157, true, (313103/1000000)⟩, ⟨68, true, (226337/1000000)⟩, ⟨36, true, (60037/250000)⟩, ⟨369, true, (96747/500000)⟩, ⟨138, true, (244251/1000000)⟩, ⟨356, true, (105523/200000)⟩, ⟨367, true, (227381/1000000)⟩, ⟨137, true, (150183/500000)⟩, ⟨478, true, (142117/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨346, false, (8150874617/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 60, 67, 69, 71, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [64, 42, 86, 10, 30, 80, 73], ⟨678, true, (128971/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [64, 48, 31, 89, 90, 19], ⟨147, true, (281171/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,6, false⟩, [65, 49, 32, 90, 11, 19], ⟨467, true, (70319/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [66, 50, 33, 91, 24, 19], ⟨479, true, (61537/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [67, 51, 34, 92, 42, 7, 18], ⟨567, true, (4153/20000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [68, 52, 35, 93, 25, 81, 18], ⟨579, true, (6823/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [68, 42, 92, 15, 95, 93], ⟨126, true, (113449/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [65, 4, 52, 33, 107, 106, 103], ⟨27, true, (130439/1000000)⟩⟩]
def state78 : List Endpoint := [⟨27, true, (130439/1000000)⟩, ⟨126, true, (113449/1000000)⟩, ⟨579, true, (6823/25000)⟩, ⟨567, true, (4153/20000)⟩, ⟨479, true, (61537/250000)⟩, ⟨467, true, (70319/500000)⟩, ⟨147, true, (281171/1000000)⟩, ⟨678, true, (128971/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [58, 47, 54, 90, 92, 85, 26], ⟨478, true, (5687/40000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [58, 4, 54, 91, 60, 84, 83], ⟨179, true, (122087/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [65, 83, 6, 1, 95, 53, 61], ⟨137, true, (37599/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [66, 84, 7, 2, 67, 59], ⟨147, false, (43503/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [65, 85, 6, 46, 105, 104, 37], ⟨37, true, (175747/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 86, 7, 47, 57, 19, 55], ⟨367, true, (114043/500000)⟩⟩, ⟨.polynomial 104, [1, 49, 40], ⟨34, true, (622333/1000000)⟩⟩, ⟨.polynomial 0, [56, 15, 96], ⟨13, true, (473063/1000000)⟩⟩]
def state79 : List Endpoint := [⟨13, true, (473063/1000000)⟩, ⟨34, true, (622333/1000000)⟩, ⟨367, true, (114043/500000)⟩, ⟨37, true, (175747/500000)⟩, ⟨147, false, (43503/125000)⟩, ⟨137, true, (37599/125000)⟩, ⟨179, true, (122087/1000000)⟩, ⟨478, true, (5687/40000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 73, [21, 47, 50], ⟨58, true, (312157/500000)⟩⟩, ⟨.polynomial 74, [108, 54, 28], ⟨59, true, (450323/1000000)⟩⟩, ⟨.polynomial 105, [18, 58, 51], ⟨18, true, (126093/250000)⟩⟩, ⟨.polynomial 106, [23, 56, 21], ⟨79, true, (17361/40000)⟩⟩, ⟨.polynomial 107, [60, 57, 21], ⟨89, true, (568763/1000000)⟩⟩, ⟨.polynomial 75, [109, 51, 12], ⟨248, true, (234079/500000)⟩⟩, ⟨.polynomial 76, [31, 108, 58], ⟨249, true, (324993/500000)⟩⟩, ⟨.polynomial 4, [31, 109, 25], ⟨279, true, (241039/500000)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (241039/500000)⟩, ⟨249, true, (324993/500000)⟩, ⟨248, true, (234079/500000)⟩, ⟨89, true, (568763/1000000)⟩, ⟨79, true, (17361/40000)⟩, ⟨18, true, (126093/250000)⟩, ⟨59, true, (450323/1000000)⟩, ⟨58, true, (312157/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨279, true, (241039/500000)⟩, ⟨249, true, (324993/500000)⟩, ⟨248, true, (234079/500000)⟩, ⟨89, true, (568763/1000000)⟩, ⟨79, true, (17361/40000)⟩, ⟨18, true, (126093/250000)⟩, ⟨59, true, (450323/1000000)⟩, ⟨58, true, (312157/500000)⟩, ⟨13, true, (473063/1000000)⟩, ⟨34, true, (622333/1000000)⟩, ⟨367, true, (114043/500000)⟩, ⟨147, false, (43503/125000)⟩, ⟨137, true, (37599/125000)⟩, ⟨179, true, (122087/1000000)⟩, ⟨478, true, (5687/40000)⟩, ⟨27, true, (130439/1000000)⟩, ⟨126, true, (113449/1000000)⟩, ⟨579, true, (6823/25000)⟩, ⟨567, true, (4153/20000)⟩, ⟨479, true, (61537/250000)⟩, ⟨147, true, (281171/1000000)⟩, ⟨678, true, (128971/1000000)⟩, ⟨16, true, (27983/200000)⟩, ⟨689, true, (58627/250000)⟩, ⟨57, true, (27507/100000)⟩, ⟨268, true, (139989/500000)⟩, ⟨246, true, (14103/50000)⟩, ⟨569, true, (49881/200000)⟩, ⟨123, true, (248589/500000)⟩, ⟨158, true, (112581/200000)⟩, ⟨258, true, (7067/12500)⟩, ⟨128, true, (285291/500000)⟩, ⟨235, true, (115721/200000)⟩, ⟨234, true, (248589/500000)⟩, ⟨39, true, (13539/25000)⟩, ⟨347, true, (132951/1000000)⟩, ⟨257, true, (107189/500000)⟩, ⟨379, true, (230007/1000000)⟩, ⟨178, true, (131803/1000000)⟩, ⟨156, true, (238141/1000000)⟩, ⟨578, true, (117999/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 31, 33, 35, 36, 39, 43, 46, 47, 48, 49, 50, 51, 52, 53, 56, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 79, [25, 78, 23], ⟨289, true, (303743/500000)⟩⟩, ⟨.polynomial 108, [75, 38, 18], ⟨359, true, (595927/1000000)⟩⟩, ⟨.polynomial 5, [22, 16, 40], ⟨148, true, (555149/1000000)⟩⟩, ⟨.polynomial 81, [17, 22, 68], ⟨489, true, (481323/1000000)⟩⟩, ⟨.polynomial 121, [44, 21, 69], ⟨589, true, (483919/1000000)⟩⟩, ⟨.polynomial 82, [86, 75, 85, 76, 16], ⟨245, true, (115229/500000)⟩⟩, ⟨.polynomial 83, [87, 20, 86, 3, 61], ⟨147, true, (140633/500000)⟩⟩, ⟨.polynomial 84, [87, 3, 8, 21, 62], ⟨479, true, (49249/200000)⟩⟩]
def state81 : List Endpoint := [⟨479, true, (49249/200000)⟩, ⟨147, true, (140633/500000)⟩, ⟨245, true, (115229/500000)⟩, ⟨589, true, (483919/1000000)⟩, ⟨489, true, (481323/1000000)⟩, ⟨148, true, (555149/1000000)⟩, ⟨359, true, (595927/1000000)⟩, ⟨289, true, (303743/500000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 112, [92, 77, 15, 84, 69], ⟨358, true, (59993/500000)⟩⟩, ⟨.polynomial 113, [93, 6, 14, 85, 70], ⟨138, true, (122361/500000)⟩⟩, ⟨.polynomial 86, [94, 6, 13, 86, 71], ⟨389, true, (46283/200000)⟩⟩, ⟨.polynomial 122, [78, 34, 6, 77, 58], ⟨189, true, (80099/500000)⟩⟩, ⟨.polynomial 26, [85, 18, 78, 97, 56, 95, 72], ⟨369, true, (193703/1000000)⟩⟩, ⟨.polynomial 114, [45, 35, 88, 101, 41, 96, 66], ⟨36, true, (241143/1000000)⟩⟩, ⟨.polynomial 27, [43, 102, 45, 97, 44, 36, 67], ⟨68, true, (227117/1000000)⟩⟩, ⟨.polynomial 30, [90, 95, 27, 9, 89, 96, 74], ⟨157, true, (156637/500000)⟩⟩]
def state82 : List Endpoint := [⟨157, true, (156637/500000)⟩, ⟨68, true, (227117/1000000)⟩, ⟨36, true, (241143/1000000)⟩, ⟨369, true, (193703/1000000)⟩, ⟨189, true, (80099/500000)⟩, ⟨389, true, (46283/200000)⟩, ⟨138, true, (122361/500000)⟩, ⟨358, true, (59993/500000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 40, [106, 89, 99, 44, 104, 91, 79], ⟨256, true, (50573/250000)⟩⟩, ⟨.polynomial 89, [105, 61, 95, 25, 103, 90, 74], ⟨69, true, (108133/1000000)⟩⟩, ⟨.polynomial 42, [44, 62, 96, 95, 19, 91, 75], ⟨469, true, (274951/1000000)⟩⟩, ⟨.polynomial 123, [111, 89, 104, 99, 109, 54, 77], ⟨47, true, (68987/500000)⟩⟩, ⟨.polynomial 48, [17, 94, 10, 90, 96, 4, 71], ⟨578, true, (118109/1000000)⟩⟩, ⟨.polynomial 49, [12, 43, 28, 94, 105, 60, 85], ⟨168, true, (433/3125)⟩⟩, ⟨.polynomial 115, [107, 88, 20, 44, 28, 95, 84], ⟨156, true, (59693/250000)⟩⟩, ⟨.polynomial 92, [108, 88, 29, 95, 57, 2, 73], ⟨78, true, (9273/40000)⟩⟩]
def state83 : List Endpoint := [⟨78, true, (9273/40000)⟩, ⟨156, true, (59693/250000)⟩, ⟨168, true, (433/3125)⟩, ⟨578, true, (118109/1000000)⟩, ⟨47, true, (68987/500000)⟩, ⟨469, true, (274951/1000000)⟩, ⟨69, true, (108133/1000000)⟩, ⟨256, true, (50573/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 55, [57, 62, 105, 96, 52, 38, 75], ⟨278, true, (58453/250000)⟩⟩, ⟨.polynomial 56, [100, 90, 92, 97, 69, 4, 75], ⟨178, true, (13183/100000)⟩⟩, ⟨.polynomial 116, [35, 91, 102, 30, 110, 18, 87], ⟨379, true, (230387/1000000)⟩⟩, ⟨.polynomial 58, [59, 92, 101, 26, 63, 16, 73], ⟨237, true, (136409/500000)⟩⟩, ⟨.polynomial 124, [22, 93, 98, 27, 108, 23, 76], ⟨257, true, (53761/250000)⟩⟩, ⟨.polynomial 117, [74, 94, 99, 18, 103, 25, 75], ⟨347, true, (133103/1000000)⟩⟩, ⟨.polynomial 118, [16, 52, 103], ⟨13, true, (237029/500000)⟩⟩, ⟨.polynomial 93, [17, 13, 18], ⟨39, true, (542979/1000000)⟩⟩]
def state84 : List Endpoint := [⟨39, true, (542979/1000000)⟩, ⟨13, true, (237029/500000)⟩, ⟨347, true, (133103/1000000)⟩, ⟨257, true, (53761/250000)⟩, ⟨237, true, (136409/500000)⟩, ⟨379, true, (230387/1000000)⟩, ⟨178, true, (13183/100000)⟩, ⟨278, true, (58453/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 95, [115, 14, 59], ⟨59, true, (225269/500000)⟩⟩, ⟨.polynomial 125, [57, 9, 12], ⟨58, true, (156251/250000)⟩⟩, ⟨.polynomial 103, [6, 114, 4], ⟨234, true, (498921/1000000)⟩⟩, ⟨.polynomial 60, [7, 6, 109], ⟨235, true, (290431/500000)⟩⟩, ⟨.polynomial 62, [117, 116, 47], ⟨127, true, (48389/100000)⟩⟩, ⟨.polynomial 96, [118, 39, 86], ⟨128, true, (57151/100000)⟩⟩, ⟨.polynomial 97, [64, 116, 19], ⟨249, true, (650011/1000000)⟩⟩, ⟨.polynomial 64, [22, 117, 66], ⟨259, true, (544697/1000000)⟩⟩]
def state85 : List Endpoint := [⟨259, true, (544697/1000000)⟩, ⟨249, true, (650011/1000000)⟩, ⟨128, true, (57151/100000)⟩, ⟨127, true, (48389/100000)⟩, ⟨235, true, (290431/500000)⟩, ⟨234, true, (498921/1000000)⟩, ⟨58, true, (156251/250000)⟩, ⟨59, true, (225269/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨259, true, (544697/1000000)⟩, ⟨249, true, (650011/1000000)⟩, ⟨128, true, (57151/100000)⟩, ⟨127, true, (48389/100000)⟩, ⟨235, true, (290431/500000)⟩, ⟨234, true, (498921/1000000)⟩, ⟨58, true, (156251/250000)⟩, ⟨59, true, (225269/500000)⟩, ⟨39, true, (542979/1000000)⟩, ⟨13, true, (237029/500000)⟩, ⟨347, true, (133103/1000000)⟩, ⟨257, true, (53761/250000)⟩, ⟨237, true, (136409/500000)⟩, ⟨379, true, (230387/1000000)⟩, ⟨178, true, (13183/100000)⟩, ⟨278, true, (58453/250000)⟩, ⟨156, true, (59693/250000)⟩, ⟨168, true, (433/3125)⟩, ⟨578, true, (118109/1000000)⟩, ⟨47, true, (68987/500000)⟩, ⟨469, true, (274951/1000000)⟩, ⟨69, true, (108133/1000000)⟩, ⟨256, true, (50573/250000)⟩, ⟨157, true, (156637/500000)⟩, ⟨68, true, (227117/1000000)⟩, ⟨36, true, (241143/1000000)⟩, ⟨369, true, (193703/1000000)⟩, ⟨189, true, (80099/500000)⟩, ⟨389, true, (46283/200000)⟩, ⟨138, true, (122361/500000)⟩, ⟨479, true, (49249/200000)⟩, ⟨147, true, (140633/500000)⟩, ⟨245, true, (115229/500000)⟩, ⟨289, true, (303743/500000)⟩, ⟨279, true, (241039/500000)⟩, ⟨367, true, (114043/500000)⟩, ⟨137, true, (37599/125000)⟩, ⟨179, true, (122087/1000000)⟩, ⟨478, true, (5687/40000)⟩, ⟨27, true, (130439/1000000)⟩, ⟨126, true, (113449/1000000)⟩, ⟨579, true, (6823/25000)⟩, ⟨567, true, (4153/20000)⟩, ⟨678, true, (128971/1000000)⟩, ⟨16, true, (27983/200000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (27336017/251000000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨24, true, (5027797527/25200400000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 39, 40, 50, 52, 53, 54, 55, 56, 57, 58, 61, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 98, [11, 15, 18], ⟨258, true, (113393/200000)⟩⟩, ⟨.polynomial 67, [79, 14, 42], ⟨359, true, (596307/1000000)⟩⟩, ⟨.polynomial 68, [33, 40, 16], ⟨148, true, (555271/1000000)⟩⟩, ⟨.polynomial 69, [41, 33, 72], ⟨489, true, (24071/50000)⟩⟩, ⟨.polynomial 70, [27, 22, 18], ⟨158, true, (563213/1000000)⟩⟩, ⟨.polynomial 99, [47, 23, 48], ⟨568, true, (45473/100000)⟩⟩, ⟨.polynomial 71, [24, 47, 75], ⟨589, true, (484029/1000000)⟩⟩, ⟨.polynomial 100, [12], ⟨123, true, (498921/1000000)⟩⟩]
def state86 : List Endpoint := [⟨123, true, (498921/1000000)⟩, ⟨589, true, (484029/1000000)⟩, ⟨568, true, (45473/100000)⟩, ⟨158, true, (563213/1000000)⟩, ⟨489, true, (24071/50000)⟩, ⟨148, true, (555271/1000000)⟩, ⟨359, true, (596307/1000000)⟩, ⟨258, true, (113393/200000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [75, 85, 52, 33, 15, 6, 79], ⟨569, true, (1563/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [73, 25, 53, 96, 105, 13, 1], ⟨236, true, (253623/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [74, 26, 54, 97, 105, 42, 95], ⟨246, true, (1763/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [75, 27, 55, 98, 50, 22, 14], ⟨267, true, (9909/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [76, 28, 56, 99, 103, 11, 14], ⟨268, true, (56117/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [75, 91, 24, 25, 105, 38, 100], ⟨67, true, (135307/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,5, false⟩, [75, 91, 54, 4, 46, 63, 89], ⟨456, true, (69519/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [76, 92, 55, 5, 49, 28, 52], ⟨679, true, (19143/100000)⟩⟩]
def state87 : List Endpoint := [⟨679, true, (19143/100000)⟩, ⟨456, true, (69519/500000)⟩, ⟨67, true, (135307/1000000)⟩, ⟨268, true, (56117/200000)⟩, ⟨267, true, (9909/50000)⟩, ⟨246, true, (1763/6250)⟩, ⟨236, true, (253623/1000000)⟩, ⟨569, true, (1563/6250)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [77, 93, 56, 6, 49, 44, 43], ⟨689, true, (235467/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [77, 43, 99, 7, 110, 26, 103], ⟨16, true, (140063/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [77, 56, 33, 102, 103, 15], ⟨147, true, (140643/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [78, 57, 34, 103, 20, 15], ⟨479, true, (246267/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,6, false⟩, [79, 58, 35, 104, 42, 5, 14], ⟨567, true, (41577/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [80, 59, 36, 105, 21, 93, 14], ⟨579, true, (273563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [80, 42, 104, 11, 107, 105], ⟨126, true, (113451/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [70, 46, 59, 101, 103, 96, 20], ⟨478, true, (142199/1000000)⟩⟩]
def state88 : List Endpoint := [⟨478, true, (142199/1000000)⟩, ⟨126, true, (113451/1000000)⟩, ⟨579, true, (273563/1000000)⟩, ⟨567, true, (41577/200000)⟩, ⟨479, true, (246267/1000000)⟩, ⟨147, true, (140643/500000)⟩, ⟨16, true, (140063/1000000)⟩, ⟨689, true, (235467/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨478, true, (142199/1000000)⟩, ⟨126, true, (113451/1000000)⟩, ⟨579, true, (273563/1000000)⟩, ⟨567, true, (41577/200000)⟩, ⟨479, true, (246267/1000000)⟩, ⟨147, true, (140643/500000)⟩, ⟨16, true, (140063/1000000)⟩, ⟨689, true, (235467/1000000)⟩, ⟨679, true, (19143/100000)⟩, ⟨67, true, (135307/1000000)⟩, ⟨268, true, (56117/200000)⟩, ⟨267, true, (9909/50000)⟩, ⟨246, true, (1763/6250)⟩, ⟨569, true, (1563/6250)⟩, ⟨123, true, (498921/1000000)⟩, ⟨158, true, (563213/1000000)⟩, ⟨258, true, (113393/200000)⟩, ⟨128, true, (57151/100000)⟩, ⟨235, true, (290431/500000)⟩, ⟨234, true, (498921/1000000)⟩, ⟨58, true, (156251/250000)⟩, ⟨39, true, (542979/1000000)⟩, ⟨347, true, (133103/1000000)⟩, ⟨257, true, (53761/250000)⟩, ⟨379, true, (230387/1000000)⟩, ⟨178, true, (13183/100000)⟩, ⟨278, true, (58453/250000)⟩, ⟨156, true, (59693/250000)⟩, ⟨168, true, (433/3125)⟩, ⟨578, true, (118109/1000000)⟩, ⟨47, true, (68987/500000)⟩, ⟨469, true, (274951/1000000)⟩, ⟨69, true, (108133/1000000)⟩, ⟨68, true, (227117/1000000)⟩, ⟨36, true, (241143/1000000)⟩, ⟨138, true, (122361/500000)⟩, ⟨367, true, (114043/500000)⟩, ⟨149, true, (2097/20000)⟩, ⟨356, false, (659703/1000000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨569, false, (20936853/50200000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨125, false, (10236753893/12600200000)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨29, true, (27336017/251000000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 19, 23, 26, 28, 29, 30, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 53, 59, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [38, 3, 36, 69, 40, 62, 61], ⟨179, true, (3053/25000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [45, 61, 5, 1, 73, 36, 41], ⟨137, true, (301007/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [46, 62, 6, 2, 47, 39], ⟨147, false, (43499/125000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [45, 63, 5, 32, 82, 81, 24], ⟨37, true, (87961/250000)⟩⟩, ⟨.polynomial 104, [0, 34, 26], ⟨34, true, (622921/1000000)⟩⟩, ⟨.polynomial 0, [39, 11, 73], ⟨13, true, (237103/500000)⟩⟩, ⟨.polynomial 74, [83, 38, 19], ⟨59, true, (451213/1000000)⟩⟩, ⟨.polynomial 105, [13, 40, 35], ⟨18, true, (25287/50000)⟩⟩]
def state89 : List Endpoint := [⟨18, true, (25287/50000)⟩, ⟨59, true, (451213/1000000)⟩, ⟨13, true, (237103/500000)⟩, ⟨34, true, (622921/1000000)⟩, ⟨37, true, (87961/250000)⟩, ⟨147, false, (43499/125000)⟩, ⟨137, true, (301007/1000000)⟩, ⟨179, true, (3053/25000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 106, [17, 40, 16], ⟨79, true, (43487/100000)⟩⟩, ⟨.polynomial 107, [42, 41, 16], ⟨89, true, (570717/1000000)⟩⟩, ⟨.polynomial 75, [84, 36, 10], ⟨248, true, (469011/1000000)⟩⟩, ⟨.polynomial 76, [23, 84, 42], ⟨249, true, (650031/1000000)⟩⟩, ⟨.polynomial 4, [23, 85, 20], ⟨279, true, (48261/100000)⟩⟩, ⟨.polynomial 79, [23, 86, 20], ⟨289, true, (152263/250000)⟩⟩, ⟨.polynomial 108, [83, 38, 16], ⟨359, true, (11939/20000)⟩⟩, ⟨.polynomial 5, [20, 15, 40], ⟨148, true, (111063/200000)⟩⟩]
def state90 : List Endpoint := [⟨148, true, (111063/200000)⟩, ⟨359, true, (11939/20000)⟩, ⟨289, true, (152263/250000)⟩, ⟨279, true, (48261/100000)⟩, ⟨249, true, (650031/1000000)⟩, ⟨248, true, (469011/1000000)⟩, ⟨89, true, (570717/1000000)⟩, ⟨79, true, (43487/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 81, [16, 20, 76], ⟨489, true, (240733/500000)⟩⟩, ⟨.polynomial 121, [46, 19, 77], ⟨589, true, (7573/15625)⟩⟩, ⟨.polynomial 82, [93, 83, 92, 84, 15], ⟨245, true, (230479/1000000)⟩⟩, ⟨.polynomial 83, [94, 19, 93, 3, 69], ⟨147, true, (140663/500000)⟩⟩, ⟨.polynomial 84, [94, 3, 8, 20, 70], ⟨479, true, (61577/250000)⟩⟩, ⟨.polynomial 112, [99, 85, 41, 92, 77], ⟨358, true, (120087/1000000)⟩⟩, ⟨.polynomial 113, [100, 6, 14, 93, 78], ⟨138, true, (244973/1000000)⟩⟩, ⟨.polynomial 86, [101, 6, 13, 94, 79], ⟨389, true, (46349/200000)⟩⟩]
def state91 : List Endpoint := [⟨389, true, (46349/200000)⟩, ⟨138, true, (244973/1000000)⟩, ⟨358, true, (120087/1000000)⟩, ⟨479, true, (61577/250000)⟩, ⟨147, true, (140663/500000)⟩, ⟨245, true, (230479/1000000)⟩, ⟨589, true, (7573/15625)⟩, ⟨489, true, (240733/500000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 122, [86, 31, 6, 85, 67], ⟨189, true, (8029/50000)⟩⟩, ⟨.polynomial 26, [93, 18, 86, 104, 65, 102, 80], ⟨369, true, (193829/1000000)⟩⟩, ⟨.polynomial 114, [44, 32, 96, 108, 40, 103, 75], ⟨36, true, (241837/1000000)⟩⟩, ⟨.polynomial 27, [42, 109, 44, 104, 43, 33, 76], ⟨68, true, (113819/500000)⟩⟩, ⟨.polynomial 30, [98, 102, 26, 9, 97, 103, 82], ⟨157, true, (313359/1000000)⟩⟩, ⟨.polynomial 40, [113, 97, 106, 43, 111, 99, 87], ⟨256, true, (101269/500000)⟩⟩, ⟨.polynomial 89, [112, 70, 103, 24, 110, 98, 82], ⟨69, true, (54147/500000)⟩⟩, ⟨.polynomial 42, [43, 71, 104, 103, 19, 99, 83], ⟨469, true, (274963/1000000)⟩⟩]
def state92 : List Endpoint := [⟨469, true, (274963/1000000)⟩, ⟨69, true, (54147/500000)⟩, ⟨256, true, (101269/500000)⟩, ⟨157, true, (313359/1000000)⟩, ⟨68, true, (113819/500000)⟩, ⟨36, true, (241837/1000000)⟩, ⟨369, true, (193829/1000000)⟩, ⟨189, true, (8029/50000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨469, true, (274963/1000000)⟩, ⟨69, true, (54147/500000)⟩, ⟨256, true, (101269/500000)⟩, ⟨157, true, (313359/1000000)⟩, ⟨68, true, (113819/500000)⟩, ⟨36, true, (241837/1000000)⟩, ⟨369, true, (193829/1000000)⟩, ⟨189, true, (8029/50000)⟩, ⟨389, true, (46349/200000)⟩, ⟨138, true, (244973/1000000)⟩, ⟨358, true, (120087/1000000)⟩, ⟨479, true, (61577/250000)⟩, ⟨147, true, (140663/500000)⟩, ⟨245, true, (230479/1000000)⟩, ⟨589, true, (7573/15625)⟩, ⟨489, true, (240733/500000)⟩, ⟨148, true, (111063/200000)⟩, ⟨359, true, (11939/20000)⟩, ⟨289, true, (152263/250000)⟩, ⟨279, true, (48261/100000)⟩, ⟨248, true, (469011/1000000)⟩, ⟨79, true, (43487/100000)⟩, ⟨59, true, (451213/1000000)⟩, ⟨34, true, (622921/1000000)⟩, ⟨137, true, (301007/1000000)⟩, ⟨179, true, (3053/25000)⟩, ⟨478, true, (142199/1000000)⟩, ⟨126, true, (113451/1000000)⟩, ⟨579, true, (273563/1000000)⟩, ⟨16, true, (140063/1000000)⟩, ⟨246, true, (1763/6250)⟩, ⟨569, true, (1563/6250)⟩, ⟨123, true, (498921/1000000)⟩, ⟨235, true, (290431/500000)⟩, ⟨234, true, (498921/1000000)⟩, ⟨58, true, (156251/250000)⟩, ⟨347, true, (133103/1000000)⟩, ⟨257, true, (53761/250000)⟩, ⟨178, true, (13183/100000)⟩, ⟨156, true, (59693/250000)⟩, ⟨149, true, (2097/20000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨28, true, (15550071913/126002000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 27, 30, 31, 32, 33, 34, 38, 44, 45, 46, 50, 51, 52, 54, 55, 57, 59, 69, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 123, [84, 65, 79, 74, 83, 36, 53], ⟨47, true, (27603/200000)⟩⟩, ⟨.polynomial 48, [17, 70, 10, 66, 72, 4, 49], ⟨578, true, (118163/1000000)⟩⟩, ⟨.polynomial 49, [12, 31, 37, 70, 80, 41, 61], ⟨168, true, (138811/1000000)⟩⟩, ⟨.polynomial 115, [82, 64, 20, 32, 25, 71, 60], ⟨156, true, (239159/1000000)⟩⟩, ⟨.polynomial 55, [38, 42, 79, 71, 36, 30, 52], ⟨278, true, (46877/200000)⟩⟩, ⟨.polynomial 56, [75, 65, 67, 72, 47, 3, 52], ⟨178, true, (131843/1000000)⟩⟩, ⟨.polynomial 116, [29, 66, 77, 27, 84, 17, 62], ⟨379, true, (28827/125000)⟩⟩, ⟨.polynomial 58, [40, 67, 76, 25, 44, 15, 51], ⟨237, true, (17113/62500)⟩⟩]
def state93 : List Endpoint := [⟨237, true, (17113/62500)⟩, ⟨379, true, (28827/125000)⟩, ⟨178, true, (131843/1000000)⟩, ⟨278, true, (46877/200000)⟩, ⟨156, true, (239159/1000000)⟩, ⟨168, true, (138811/1000000)⟩, ⟨578, true, (118163/1000000)⟩, ⟨47, true, (27603/200000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 124, [21, 68, 73, 26, 82, 22, 53], ⟨257, true, (8617/40000)⟩⟩, ⟨.polynomial 117, [52, 69, 74, 17, 78, 24, 53], ⟨347, true, (66589/500000)⟩⟩, ⟨.polynomial 118, [15, 39, 78], ⟨13, true, (4749/10000)⟩⟩, ⟨.polynomial 93, [16, 12, 17], ⟨39, true, (13599/25000)⟩⟩, ⟨.polynomial 95, [89, 13, 43], ⟨59, true, (225687/500000)⟩⟩, ⟨.polynomial 103, [5, 87, 3], ⟨234, true, (249993/500000)⟩⟩, ⟨.polynomial 60, [6, 5, 83], ⟨235, true, (582233/1000000)⟩⟩, ⟨.polynomial 96, [90, 35, 61], ⟨128, true, (572363/1000000)⟩⟩]
def state94 : List Endpoint := [⟨128, true, (572363/1000000)⟩, ⟨235, true, (582233/1000000)⟩, ⟨234, true, (249993/500000)⟩, ⟨59, true, (225687/500000)⟩, ⟨39, true, (13599/25000)⟩, ⟨13, true, (4749/10000)⟩, ⟨347, true, (66589/500000)⟩, ⟨257, true, (8617/40000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 97, [46, 89, 16], ⟨249, true, (650043/1000000)⟩⟩, ⟨.polynomial 64, [19, 90, 48], ⟨259, true, (272809/500000)⟩⟩, ⟨.polynomial 98, [9, 13, 16], ⟨258, true, (567973/1000000)⟩⟩, ⟨.polynomial 67, [88, 12, 47], ⟨359, true, (597179/1000000)⟩⟩, ⟨.polynomial 68, [32, 46, 14], ⟨148, true, (69421/125000)⟩⟩, ⟨.polynomial 69, [47, 32, 81], ⟨489, true, (481507/1000000)⟩⟩, ⟨.polynomial 71, [20, 50, 82], ⟨589, true, (242363/500000)⟩⟩, ⟨.polynomial 100, [9], ⟨123, true, (249993/500000)⟩⟩]
def state95 : List Endpoint := [⟨123, true, (249993/500000)⟩, ⟨589, true, (242363/500000)⟩, ⟨489, true, (481507/1000000)⟩, ⟨148, true, (69421/125000)⟩, ⟨359, true, (597179/1000000)⟩, ⟨258, true, (567973/1000000)⟩, ⟨259, true, (272809/500000)⟩, ⟨249, true, (650043/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,9, false⟩, [82, 92, 53, 29, 11, 4, 86], ⟨569, true, (50099/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [80, 21, 54, 102, 109, 10, 1], ⟨236, true, (254173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [81, 22, 55, 103, 106, 7, 10], ⟨268, true, (140509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [80, 96, 18, 19, 108, 32, 104], ⟨67, true, (135581/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [80, 96, 55, 2, 47, 21, 53], ⟨679, true, (191567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [81, 97, 56, 3, 47, 37, 36], ⟨689, true, (236007/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 36, 103, 4, 112, 19, 106], ⟨16, true, (140167/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 4,1, false⟩, [81, 57, 26, 105, 106, 10], ⟨147, true, (140667/500000)⟩⟩]
def state96 : List Endpoint := [⟨147, true, (140667/500000)⟩, ⟨16, true, (140167/1000000)⟩, ⟨689, true, (236007/1000000)⟩, ⟨679, true, (191567/1000000)⟩, ⟨67, true, (135581/1000000)⟩, ⟨268, true, (140509/500000)⟩, ⟨236, true, (254173/1000000)⟩, ⟨569, true, (50099/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨147, true, (140667/500000)⟩, ⟨16, true, (140167/1000000)⟩, ⟨689, true, (236007/1000000)⟩, ⟨679, true, (191567/1000000)⟩, ⟨67, true, (135581/1000000)⟩, ⟨268, true, (140509/500000)⟩, ⟨569, true, (50099/200000)⟩, ⟨123, true, (249993/500000)⟩, ⟨589, true, (242363/500000)⟩, ⟨489, true, (481507/1000000)⟩, ⟨148, true, (69421/125000)⟩, ⟨259, true, (272809/500000)⟩, ⟨249, true, (650043/1000000)⟩, ⟨235, true, (582233/1000000)⟩, ⟨234, true, (249993/500000)⟩, ⟨39, true, (13599/25000)⟩, ⟨347, true, (66589/500000)⟩, ⟨257, true, (8617/40000)⟩, ⟨379, true, (28827/125000)⟩, ⟨178, true, (131843/1000000)⟩, ⟨278, true, (46877/200000)⟩, ⟨168, true, (138811/1000000)⟩, ⟨578, true, (118163/1000000)⟩, ⟨47, true, (27603/200000)⟩, ⟨69, true, (54147/500000)⟩, ⟨256, true, (101269/500000)⟩, ⟨157, true, (313359/1000000)⟩, ⟨68, true, (113819/500000)⟩, ⟨138, true, (244973/1000000)⟩, ⟨137, true, (301007/1000000)⟩, ⟨478, true, (142199/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨248, false, (3509570801/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 17, 18, 20, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 41, 56, 58, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 4,9, false⟩, [41, 30, 20, 63, 12, 9], ⟨479, true, (123159/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [42, 31, 21, 64, 12, 53, 9], ⟨579, true, (136967/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 28, 31, 60, 62, 55, 12], ⟨478, true, (14221/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [39, 52, 2, 0, 64, 31, 36], ⟨137, true, (301121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [40, 53, 3, 1, 41, 35], ⟨147, false, (173989/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [40, 54, 3, 27, 73, 72, 20], ⟨37, true, (176037/500000)⟩⟩, ⟨.polynomial 104, [0, 29, 22], ⟨34, true, (623267/1000000)⟩⟩, ⟨.polynomial 74, [73, 31, 13], ⟨59, true, (451789/1000000)⟩⟩]
def state97 : List Endpoint := [⟨59, true, (451789/1000000)⟩, ⟨34, true, (623267/1000000)⟩, ⟨37, true, (176037/500000)⟩, ⟨147, false, (173989/500000)⟩, ⟨137, true, (301121/1000000)⟩, ⟨478, true, (14221/100000)⟩, ⟨579, true, (136967/500000)⟩, ⟨479, true, (123159/500000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 105, [9, 35, 29], ⟨18, true, (63327/125000)⟩⟩, ⟨.polynomial 106, [13, 33, 12], ⟨79, true, (217721/500000)⟩⟩, ⟨.polynomial 107, [37, 34, 12], ⟨89, true, (571939/1000000)⟩⟩, ⟨.polynomial 77, [36, 73, 17], ⟨259, true, (546033/1000000)⟩⟩, ⟨.polynomial 79, [17, 74, 14], ⟨289, true, (24401/40000)⟩⟩, ⟨.polynomial 108, [71, 31, 11], ⟨359, true, (11951/20000)⟩⟩, ⟨.polynomial 5, [14, 11, 33], ⟨148, true, (555387/1000000)⟩⟩, ⟨.polynomial 81, [12, 14, 64], ⟨489, true, (60191/125000)⟩⟩]
def state98 : List Endpoint := [⟨489, true, (60191/125000)⟩, ⟨148, true, (555387/1000000)⟩, ⟨359, true, (11951/20000)⟩, ⟨289, true, (24401/40000)⟩, ⟨259, true, (546033/1000000)⟩, ⟨89, true, (571939/1000000)⟩, ⟨79, true, (217721/500000)⟩, ⟨18, true, (63327/125000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 121, [38, 14, 65], ⟨589, true, (485097/1000000)⟩⟩, ⟨.polynomial 82, [81, 71, 80, 72, 12], ⟨245, true, (28811/125000)⟩⟩, ⟨.polynomial 83, [82, 15, 81, 3, 59], ⟨147, true, (35169/125000)⟩⟩, ⟨.polynomial 113, [86, 4, 10, 79, 65], ⟨138, true, (61281/250000)⟩⟩, ⟨.polynomial 86, [87, 4, 9, 80, 66], ⟨389, true, (231943/1000000)⟩⟩, ⟨.polynomial 26, [78, 13, 71, 89, 54, 87, 66], ⟨369, true, (19391/100000)⟩⟩, ⟨.polynomial 30, [81, 85, 18, 4, 80, 86, 66], ⟨157, true, (313403/1000000)⟩⟩, ⟨.polynomial 40, [94, 80, 89, 30, 92, 82, 71], ⟨256, true, (3167/15625)⟩⟩]
def state99 : List Endpoint := [⟨256, true, (3167/15625)⟩, ⟨157, true, (313403/1000000)⟩, ⟨369, true, (19391/100000)⟩, ⟨389, true, (231943/1000000)⟩, ⟨138, true, (61281/250000)⟩, ⟨147, true, (35169/125000)⟩, ⟨245, true, (28811/125000)⟩, ⟨589, true, (485097/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def kept100 : List Endpoint := [⟨256, true, (3167/15625)⟩, ⟨157, true, (313403/1000000)⟩, ⟨369, true, (19391/100000)⟩, ⟨389, true, (231943/1000000)⟩, ⟨138, true, (61281/250000)⟩, ⟨147, true, (35169/125000)⟩, ⟨245, true, (28811/125000)⟩, ⟨589, true, (485097/1000000)⟩, ⟨489, true, (60191/125000)⟩, ⟨148, true, (555387/1000000)⟩, ⟨359, true, (11951/20000)⟩, ⟨289, true, (24401/40000)⟩, ⟨259, true, (546033/1000000)⟩, ⟨79, true, (217721/500000)⟩, ⟨59, true, (451789/1000000)⟩, ⟨34, true, (623267/1000000)⟩, ⟨137, true, (301121/1000000)⟩, ⟨478, true, (14221/100000)⟩, ⟨579, true, (136967/500000)⟩, ⟨16, true, (140167/1000000)⟩, ⟨569, true, (50099/200000)⟩, ⟨123, true, (249993/500000)⟩, ⟨235, true, (582233/1000000)⟩, ⟨234, true, (249993/500000)⟩, ⟨39, true, (13599/25000)⟩, ⟨347, true, (66589/500000)⟩, ⟨257, true, (8617/40000)⟩, ⟨178, true, (131843/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨345, true, (25239/200000)⟩, ⟨589, false, (14771625373/25200400000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨359, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (45878729187289937/63001000000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (319051891/502000000)⟩, ⟨39, false, (51181855339/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (369457/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (18620929959/25200400000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨38, true, (49114808506813/251000000000000)⟩, ⟨35, true, (369457/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (6284744917/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked100 : references state99 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 21, 22, 25, 30, 31, 37, 38, 39, 40, 41, 43, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 70, 71, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96] = some kept100 := by decide +kernel

def steps100 : List Step := [⟨.polynomial 123, [63, 47, 60, 55, 62, 25, 39], ⟨47, true, (69017/500000)⟩⟩, ⟨.polynomial 126, [8, 56, 12, 48, 13, 18, 38], ⟨479, true, (246487/1000000)⟩⟩, ⟨.polynomial 48, [11, 52, 6, 49, 54, 3, 38], ⟨578, true, (118191/1000000)⟩⟩, ⟨.polynomial 115, [63, 47, 13, 22, 17, 52, 45], ⟨156, true, (47881/200000)⟩⟩, ⟨.polynomial 92, [64, 47, 18, 52, 28, 1, 39], ⟨78, true, (116221/500000)⟩⟩, ⟨.polynomial 55, [28, 32, 61, 53, 26, 22, 41], ⟨278, true, (58683/250000)⟩⟩, ⟨.polynomial 56, [57, 49, 51, 54, 36, 3, 41], ⟨178, true, (2637/20000)⟩⟩, ⟨.polynomial 116, [22, 50, 59, 20, 66, 5, 48], ⟨379, true, (115403/500000)⟩⟩]
def state100 : List Endpoint := [⟨379, true, (115403/500000)⟩, ⟨178, true, (2637/20000)⟩, ⟨278, true, (58683/250000)⟩, ⟨78, true, (116221/500000)⟩, ⟨156, true, (47881/200000)⟩, ⟨578, true, (118191/1000000)⟩, ⟨479, true, (246487/1000000)⟩, ⟨47, true, (69017/500000)⟩] ++ kept100
theorem checked100 : replayWithCorners facts clauses kept100 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 58, [30, 51, 58, 19, 34, 11, 40], ⟨237, true, (274403/1000000)⟩⟩, ⟨.polynomial 124, [15, 52, 56, 20, 64, 16, 42], ⟨257, true, (107827/500000)⟩⟩, ⟨.polynomial 117, [41, 53, 57, 13, 60, 18, 42], ⟨347, true, (133219/1000000)⟩⟩, ⟨.polynomial 59, [10, 6, 28], ⟨48, true, (256343/500000)⟩⟩, ⟨.polynomial 103, [3, 67, 1], ⟨234, true, (250311/500000)⟩⟩, ⟨.polynomial 60, [4, 3, 63], ⟨235, true, (583057/1000000)⟩⟩, ⟨.polynomial 63, [69, 8, 31], ⟨248, true, (234971/500000)⟩⟩, ⟨.polynomial 64, [15, 69, 35], ⟨259, true, (546183/1000000)⟩⟩]
def state101 : List Endpoint := [⟨259, true, (546183/1000000)⟩, ⟨248, true, (234971/500000)⟩, ⟨235, true, (583057/1000000)⟩, ⟨234, true, (250311/500000)⟩, ⟨48, true, (256343/500000)⟩, ⟨347, true, (133219/1000000)⟩, ⟨257, true, (107827/500000)⟩, ⟨237, true, (274403/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨259, true, (546183/1000000)⟩, ⟨248, true, (234971/500000)⟩, ⟨235, true, (583057/1000000)⟩, ⟨234, true, (250311/500000)⟩, ⟨48, true, (256343/500000)⟩, ⟨237, true, (274403/1000000)⟩, ⟨379, true, (115403/500000)⟩, ⟨178, true, (2637/20000)⟩, ⟨278, true, (58683/250000)⟩, ⟨78, true, (116221/500000)⟩, ⟨156, true, (47881/200000)⟩, ⟨578, true, (118191/1000000)⟩, ⟨479, true, (246487/1000000)⟩, ⟨157, true, (313403/1000000)⟩, ⟨369, true, (19391/100000)⟩, ⟨138, true, (61281/250000)⟩, ⟨147, true, (35169/125000)⟩, ⟨137, true, (301121/1000000)⟩, ⟨478, true, (14221/100000)⟩, ⟨579, true, (136967/500000)⟩, ⟨16, true, (140167/1000000)⟩, ⟨149, true, (2097/20000)⟩, ⟨135, false, (174761/200000)⟩, ⟨139, true, (46353/250000)⟩, ⟨489, false, (36015367743/63001000000)⟩, ⟨148, false, (319051891/502000000)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (185467508950449/251000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 32, 33, 34, 35, 44, 45, 46, 49, 50, 54, 56, 59, 61, 62, 64, 65, 66, 68, 69, 70, 71, 73, 74, 77, 79] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 67, [33, 6, 19], ⟨359, true, (29887/50000)⟩⟩, ⟨.polynomial 68, [17, 19, 8], ⟨148, true, (138853/250000)⟩⟩, ⟨.polynomial 69, [20, 14, 30], ⟨489, true, (481697/1000000)⟩⟩, ⟨.polynomial 71, [14, 22, 31], ⟨589, true, (3881/8000)⟩⟩, ⟨.polynomial 100, [7], ⟨123, true, (250311/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [32, 15, 25, 44, 46, 7, 0], ⟨236, true, (50903/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [32, 20, 42, 0, 14, 37, 34], ⟨678, true, (64749/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [29, 20, 24, 40, 41, 37, 5], ⟨478, true, (28443/200000)⟩⟩]
def state102 : List Endpoint := [⟨478, true, (28443/200000)⟩, ⟨678, true, (64749/500000)⟩, ⟨236, true, (50903/200000)⟩, ⟨123, true, (250311/500000)⟩, ⟨589, true, (3881/8000)⟩, ⟨489, true, (481697/1000000)⟩, ⟨148, true, (138853/250000)⟩, ⟨359, true, (29887/50000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [32, 36, 20, 0, 43, 23, 31], ⟨137, true, (301203/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 4,1, true⟩, [33, 37, 21, 1, 34, 30], ⟨147, false, (86993/250000)⟩⟩]
def state103 : List Endpoint := [⟨147, false, (86993/250000)⟩, ⟨137, true, (301203/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-256343/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-250311/500000),[])]
def factor2 : Polynomial := [(1,[2]), (-1,[1]), ((-583057/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-234971/500000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-546183/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-29887/50000),[])]
def factor7 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor8 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-481697/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-138853/250000),[])]
def factor10 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-3881/8000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-274403/1000000),[])]
def factor14 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-28443/200000),[])]
def factor15 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-301203/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((86993/250000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-116221/500000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-64749/500000),[])]
def factor19 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-2637/20000),[])]
def factor23 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation34
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation34
def factor34 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor35 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-2097/20000),[])]
def factor39 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-19391/100000),[])]
def factor41 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-118191/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (256343/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((256343/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (250311/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((250311/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (583057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((583057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (234971/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((234971/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (546183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((546183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨359, true, (29887/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((29887/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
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
  · have he := hb (⟨489, true, (481697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((481697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (138853/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((138853/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (3881/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((3881/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨237, true, (274403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((274403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (28443/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((28443/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (301203/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((301203/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, false, (86993/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((86993/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (116221/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((116221/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (64749/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((64749/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (2637/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((2637/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation34.terms (by simpa [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (2097/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((2097/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (19391/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((19391/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (118191/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((118191/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((32159/250000),(178453/1000000)), ((125203/1000000),(21977/125000)), ((815257/1000000),(5301/6250)), ((2536/3125),(5301/6250)), ((815257/1000000),(5301/6250)), ((82161/100000),(871427/1000000)), ((2723/12500),(36907/125000)), ((457921/1000000),(21601/40000)), ((75409/100000),(757899/1000000)), ((517583/1000000),(520729/1000000)), ((957591/1000000),(96401/100000)), ((120948109/502000000),(245071/1000000)), ((125203/1000000),(33551/250000)), ((928897/1000000),(942017/1000000))]

def box0 : Box := [((31/251),(266629/1000000)), ((31/251),(65147/250000)), ((369457/500000),(220/251)), ((777093/1000000),(220/251)), ((369457/500000),(220/251)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((117251/200000),(156699/200000)), ((71329/200000),(110777/200000)), ((900599/1000000),1), ((120948109/502000000),(340333/1000000)), ((31/251),(41289/125000)), ((881807/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(376809/500000)⟩, ⟨1,1,false,(30533/100000)⟩, ⟨2,1,false,(146719/500000)⟩, ⟨3,1,false,(65147/250000)⟩, ⟨3,3,true,(777093/1000000)⟩, ⟨3,10,true,(900599/1000000)⟩, ⟨3,11,false,(340333/1000000)⟩, ⟨4,12,false,(41289/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(266629/1000000)), ((31/251),(65147/250000)), ((369457/500000),(853673/1000000)), ((789069/1000000),(220/251)), ((369457/500000),(217461/250000)), ((369457/500000),(220/251)), ((43301/200000),(12971/40000)), ((89223/200000),(110777/200000)), ((117251/200000),(156699/200000)), ((71329/200000),(110777/200000)), ((458393/500000),1), ((120948109/502000000),(321083/1000000)), ((31/251),(258263/1000000)), ((881807/1000000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(853673/1000000)⟩, ⟨5,10,true,(458393/500000)⟩, ⟨6,12,false,(55751/200000)⟩, ⟨7,4,false,(217461/250000)⟩, ⟨8,11,false,(42331/125000)⟩, ⟨8,12,false,(258263/1000000)⟩, ⟨9,3,true,(789069/1000000)⟩, ⟨9,11,false,(321083/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(266629/1000000)), ((31/251),(65147/250000)), ((369457/500000),(853673/1000000)), ((789069/1000000),(220/251)), ((369457/500000),(217461/250000)), ((743659/1000000),(13678/15625)), ((43301/200000),(312389/1000000)), ((89223/200000),(272219/500000)), ((117251/200000),(388119/500000)), ((5872/15625),(110777/200000)), ((458393/500000),1), ((120948109/502000000),(321083/1000000)), ((31/251),(62751/250000)), ((8829/10000),1)]
def cutGroup2 : List Cut := [⟨10,12,false,(62751/250000)⟩, ⟨11,5,false,(13678/15625)⟩, ⟨11,13,true,(8829/10000)⟩, ⟨12,5,true,(743659/1000000)⟩, ⟨12,6,false,(312389/1000000)⟩, ⟨12,7,false,(272219/500000)⟩, ⟨13,9,true,(5872/15625)⟩, ⟨14,8,false,(388119/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31391/125000)), ((31/251),(65147/250000)), ((369457/500000),(853673/1000000)), ((789069/1000000),(220/251)), ((369457/500000),(217461/250000)), ((743659/1000000),(13678/15625)), ((43301/200000),(155817/500000)), ((448581/1000000),(272219/500000)), ((86803/125000),(388119/500000)), ((232407/500000),(110777/200000)), ((458393/500000),1), ((120948109/502000000),(321083/1000000)), ((31/251),(62751/250000)), ((8829/10000),1)]
def cutGroup3 : List Cut := [⟨15,8,true,(593591/1000000)⟩, ⟨16,9,true,(422641/1000000)⟩, ⟨17,9,true,(425651/1000000)⟩, ⟨18,9,true,(232407/500000)⟩, ⟨19,0,false,(31391/125000)⟩, ⟨19,6,false,(155817/500000)⟩, ⟨19,7,true,(448581/1000000)⟩, ⟨20,8,true,(86803/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((15921/125000),(31391/125000)), ((31/251),(65147/250000)), ((369457/500000),(853673/1000000)), ((789069/1000000),(13678/15625)), ((369457/500000),(853673/1000000)), ((789069/1000000),(13678/15625)), ((43301/200000),(155817/500000)), ((448581/1000000),(272219/500000)), ((86803/125000),(769513/1000000)), ((119337/250000),(136657/250000)), ((458393/500000),1), ((120948109/502000000),(321083/1000000)), ((31/251),(62751/250000)), ((8829/10000),1)]
def cutGroup4 : List Cut := [⟨20,9,false,(136657/250000)⟩, ⟨21,8,false,(769513/1000000)⟩, ⟨22,9,true,(116377/250000)⟩, ⟨23,9,true,(119337/250000)⟩, ⟨24,3,false,(13678/15625)⟩, ⟨24,5,true,(789069/1000000)⟩, ⟨25,4,false,(853673/1000000)⟩, ⟨26,0,true,(15921/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15921/125000),(31391/125000)), ((24959/200000),(65147/250000)), ((369457/500000),(853419/1000000)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(218147/250000)), ((43301/200000),(155817/500000)), ((448581/1000000),(272219/500000)), ((86803/125000),(769513/1000000)), ((119337/250000),(136657/250000)), ((458393/500000),1), ((120948109/502000000),(321083/1000000)), ((24959/200000),(62751/250000)), ((8829/10000),1)]
def cutGroup5 : List Cut := [⟨27,2,false,(853419/1000000)⟩, ⟨28,4,false,(853419/1000000)⟩, ⟨29,3,false,(218147/250000)⟩, ⟨30,5,false,(218147/250000)⟩, ⟨31,12,true,(24959/200000)⟩, ⟨32,1,true,(24959/200000)⟩, ⟨33,3,false,(853419/1000000)⟩, ⟨33,4,true,(789069/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127637/1000000),(31391/125000)), ((3121/25000),(232731/1000000)), ((789069/1000000),(5301/6250)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(218147/250000)), ((43301/200000),(155817/500000)), ((448581/1000000),(272219/500000)), ((86803/125000),(769513/1000000)), ((119337/250000),(136657/250000)), ((115321/125000),1), ((120948109/502000000),(316441/1000000)), ((3121/25000),(62751/250000)), ((8829/10000),1)]
def cutGroup6 : List Cut := [⟨34,2,true,(789069/1000000)⟩, ⟨35,0,true,(127637/1000000)⟩, ⟨36,1,true,(3121/25000)⟩, ⟨37,12,true,(3121/25000)⟩, ⟨3,1,false,(232731/1000000)⟩, ⟨3,10,true,(115321/125000)⟩, ⟨3,11,false,(316441/1000000)⟩, ⟨5,2,false,(5301/6250)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127637/1000000),(31391/125000)), ((3121/25000),(232731/1000000)), ((789069/1000000),(5301/6250)), ((792967/1000000),(853419/1000000)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(174471/200000)), ((43301/200000),(155817/500000)), ((448581/1000000),(272219/500000)), ((86803/125000),(769513/1000000)), ((119337/250000),(136657/250000)), ((957591/1000000),1), ((120948109/502000000),(14941/50000)), ((3121/25000),(27961/125000)), ((928897/1000000),1)]
def cutGroup7 : List Cut := [⟨5,10,true,(957591/1000000)⟩, ⟨8,11,false,(9691/31250)⟩, ⟨8,12,false,(27961/125000)⟩, ⟨9,3,true,(792967/1000000)⟩, ⟨9,11,false,(14941/50000)⟩, ⟨38,13,true,(178881/200000)⟩, ⟨11,5,false,(174471/200000)⟩, ⟨11,13,true,(928897/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127637/1000000),(4753/20000)), ((3121/25000),(225793/1000000)), ((789069/1000000),(5301/6250)), ((198593/250000),(853419/1000000)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(174471/200000)), ((43301/200000),(148413/500000)), ((457921/1000000),(21601/40000)), ((86803/125000),(11997/15625)), ((119337/250000),(136657/250000)), ((957591/1000000),1), ((120948109/502000000),(14941/50000)), ((3121/25000),(27961/125000)), ((928897/1000000),1)]
def cutGroup8 : List Cut := [⟨12,6,false,(305413/1000000)⟩, ⟨12,7,false,(21601/40000)⟩, ⟨14,8,false,(11997/15625)⟩, ⟨19,0,false,(4753/20000)⟩, ⟨19,6,false,(148413/500000)⟩, ⟨19,7,true,(457921/1000000)⟩, ⟨20,1,false,(225793/1000000)⟩, ⟨20,3,true,(198593/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127637/1000000),(4753/20000)), ((3121/25000),(225793/1000000)), ((789069/1000000),(5301/6250)), ((198593/250000),(853419/1000000)), ((789069/1000000),(853419/1000000)), ((789069/1000000),(174471/200000)), ((2723/12500),(148413/500000)), ((457921/1000000),(21601/40000)), ((75409/100000),(757899/1000000)), ((517583/1000000),(520729/1000000)), ((957591/1000000),1), ((120948109/502000000),(276059/1000000)), ((3121/25000),(27961/125000)), ((928897/1000000),1)]
def cutGroup9 : List Cut := [⟨20,8,true,(723321/1000000)⟩, ⟨20,9,false,(520729/1000000)⟩, ⟨39,6,true,(2723/12500)⟩, ⟨21,8,false,(757899/1000000)⟩, ⟨22,9,true,(492927/1000000)⟩, ⟨22,11,false,(276059/1000000)⟩, ⟨23,8,true,(75409/100000)⟩, ⟨23,9,true,(517583/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((127637/1000000),(4753/20000)), ((3121/25000),(225793/1000000)), ((815257/1000000),(5301/6250)), ((198593/250000),(853419/1000000)), ((815257/1000000),(853419/1000000)), ((198593/250000),(174471/200000)), ((2723/12500),(36907/125000)), ((457921/1000000),(21601/40000)), ((75409/100000),(757899/1000000)), ((517583/1000000),(520729/1000000)), ((957591/1000000),(96401/100000)), ((120948109/502000000),(245071/1000000)), ((3121/25000),(33551/250000)), ((928897/1000000),(942017/1000000))]
def cutGroup10 : List Cut := [⟨23,10,false,(96401/100000)⟩, ⟨23,11,false,(245071/1000000)⟩, ⟨23,12,false,(33551/250000)⟩, ⟨23,13,false,(942017/1000000)⟩, ⟨40,6,false,(36907/125000)⟩, ⟨41,4,true,(815257/1000000)⟩, ⟨24,5,true,(198593/250000)⟩, ⟨25,2,true,(815257/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((128573/1000000),(178453/1000000)), ((15649/125000),(225793/1000000)), ((815257/1000000),(5301/6250)), ((198593/250000),(5301/6250)), ((815257/1000000),(5301/6250)), ((821547/1000000),(871427/1000000)), ((2723/12500),(36907/125000)), ((457921/1000000),(21601/40000)), ((75409/100000),(757899/1000000)), ((517583/1000000),(520729/1000000)), ((957591/1000000),(96401/100000)), ((120948109/502000000),(245071/1000000)), ((15649/125000),(33551/250000)), ((928897/1000000),(942017/1000000))]
def cutGroup11 : List Cut := [⟨25,4,false,(5301/6250)⟩, ⟨26,0,true,(128573/1000000)⟩, ⟨30,5,false,(871427/1000000)⟩, ⟨31,0,false,(178453/1000000)⟩, ⟨31,5,true,(821547/1000000)⟩, ⟨31,12,true,(15649/125000)⟩, ⟨32,1,true,(15649/125000)⟩, ⟨33,3,false,(5301/6250)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨35,0,true,(32159/250000)⟩, ⟨36,1,true,(125203/1000000)⟩, ⟨37,5,true,(82161/100000)⟩, ⟨37,12,true,(125203/1000000)⟩, ⟨3,1,false,(21977/125000)⟩, ⟨3,3,true,(2536/3125)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state103, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor5.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor5 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hkept100 := retain_endpoints hstate99 retainChecked100
  have hstate100 := replayWithCorners_sound hs hx hr hkept100 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  exact coordinate_false p hbox hs hstate103


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨3,(74187017/100400000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(120948109/502000000),false⟩)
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
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hBEQ hBHP hBPS hCFQ hCQS hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rpmpmmpppmmhh
