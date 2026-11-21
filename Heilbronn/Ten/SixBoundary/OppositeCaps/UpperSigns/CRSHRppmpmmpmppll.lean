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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpmppl

/-! The scalar contradiction of the CR/SH route Rppmpmmpmppll. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmppll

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

def splitBox : Box := [((31/251),(7727/20000)), ((31/251),(470307/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((451999/1000000),(156699/200000)), ((43301/200000),(3399/6250)), ((43301/200000),(65673/125000)), ((452191/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(153259841/502000000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-129323664523/5020000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23787957437/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-7366241709901/50200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-7165889791741/100400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-138914127/3150050000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4306003615157/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((2456623248113/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1291253185641599/25200400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-435021657833/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-70372812767879/502000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-10651/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-271575104997/5020000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((261375855681/3137500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((13883728653/156875000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-34306141933209/502000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨138, false, (57259447774087/100400000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨24, false, (3096678190561/5020000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (40877614225913/100400000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨478, true, (2955842815469/31375000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨37, true, (23787957437/200000000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (7435033310063787/12600200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((7435033310063787/12600200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (23151871415331/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((23151871415331/50200000000000))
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
    cap_seed hs (3,8,9) true (14865955043095837/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((14865955043095837/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (11572763717379/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((11572763717379/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (28640366379537/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((28640366379537/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (57259447774087/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((57259447774087/100400000000000))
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
    cap_seed hs (2,1,8) false (101551055071/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((101551055071/126002000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (50778604921/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((50778604921/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (3096678190561/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((3096678190561/5020000000000))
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
    floor_seed hs (5,8,9) false (10081309722119723/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-10081309722119723/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (40877614225913/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-40877614225913/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,8,9) false (20185740579080761/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-20185740579080761/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (2955842815469/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-2955842815469/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (20428164620463/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-20428164620463/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941541233/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941541233/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (231896213/1260020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-231896213/1260020000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (23787957437/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-23787957437/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (1,[46, 128]), (-1,[26, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 66, 41], ⟨39, true, (304939/1000000)⟩⟩, ⟨.polynomial 1, [35, 34, 26], ⟨148, true, (28021/100000)⟩⟩, ⟨.polynomial 2, [85, 62, 82, 66, 22], ⟨123, true, (983/8000)⟩⟩, ⟨.polynomial 3, [58, 49, 55, 53, 12], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 4, [54, 46, 53, 49, 11], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [59, 34, 50, 44, 13], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [60, 31, 52, 40, 8], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [84, 47, 72, 70, 17], ⟨38, true, (4231/40000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (983/8000)⟩, ⟨148, true, (28021/100000)⟩, ⟨39, true, (304939/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [76, 31, 73, 34, 24], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [66, 49, 65, 50, 22], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [51, 91, 67, 86, 72, 82, 27], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 11, [37, 93, 79, 71, 81, 70, 23], ⟨16, true, (13943/100000)⟩⟩, ⟨.polynomial 12, [34, 11, 79, 54, 80, 53, 15], ⟨67, true, (667/6250)⟩⟩, ⟨.polynomial 13, [48, 54, 40, 64, 47, 55, 18], ⟨467, true, (31743/250000)⟩⟩, ⟨.polynomial 14, [48, 54, 39, 65, 12, 55, 19], ⟨478, true, (157489/1000000)⟩⟩, ⟨.polynomial 15, [64, 40, 59, 45, 63, 41, 21], ⟨567, true, (63527/500000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (63527/500000)⟩, ⟨478, true, (157489/1000000)⟩, ⟨467, true, (31743/250000)⟩, ⟨67, true, (667/6250)⟩, ⟨16, true, (13943/100000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨689, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [65, 39, 58, 46, 63, 42, 22], ⟨569, true, (19673/125000)⟩⟩, ⟨.polynomial 17, [81, 44, 77, 61, 14, 3, 26], ⟨267, true, (104279/1000000)⟩⟩, ⟨.polynomial 18, [100, 9, 77, 83, 97, 50, 28], ⟨46, true, (114553/1000000)⟩⟩, ⟨.polynomial 19, [100, 9, 91, 75, 97, 47, 34], ⟨257, true, (57267/500000)⟩⟩, ⟨.polynomial 20, [8, 88, 46], ⟨18, true, (32543/100000)⟩⟩, ⟨.polynomial 21, [8, 89, 43], ⟨78, true, (3659/12500)⟩⟩, ⟨.polynomial 22, [9, 88, 43], ⟨69, true, (3659/12500)⟩⟩, ⟨.polynomial 23, [12, 80, 64], ⟨239, true, (32543/100000)⟩⟩]
def state2 : List Endpoint := [⟨239, true, (32543/100000)⟩, ⟨69, true, (3659/12500)⟩, ⟨78, true, (3659/12500)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (57267/500000)⟩, ⟨46, true, (114553/1000000)⟩, ⟨267, true, (104279/1000000)⟩, ⟨569, true, (19673/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 82, 46], ⟨278, true, (290279/1000000)⟩⟩, ⟨.polynomial 25, [78, 69, 11], ⟨347, true, (78243/250000)⟩⟩, ⟨.polynomial 26, [75, 70, 10], ⟨357, true, (156527/500000)⟩⟩, ⟨.polynomial 27, [76, 69, 10], ⟨359, true, (42923/125000)⟩⟩, ⟨.polynomial 28, [23, 71, 54], ⟨138, true, (306173/1000000)⟩⟩, ⟨.polynomial 29, [22, 70, 53], ⟨139, true, (306173/1000000)⟩⟩, ⟨.polynomial 30, [73, 72, 21], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 31, [65, 17, 58], ⟨146, true, (78243/250000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (42923/125000)⟩, ⟨357, true, (156527/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨278, true, (290279/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [66, 17, 57], ⟨148, true, (343489/1000000)⟩⟩, ⟨.polynomial 33, [64, 17, 60], ⟨156, true, (156527/500000)⟩⟩, ⟨.polynomial 34, [59, 58, 24], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 35, [99], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 36, [109], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [55, 68, 108, 109, 18, 75, 5], ⟨467, true, (127033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [54, 64, 106, 26, 107, 53], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 65, 107, 27, 113, 78, 76], ⟨456, true, (27003/250000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (27003/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨467, true, (127033/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (156527/500000)⟩, ⟨148, true, (343489/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨456, true, (27003/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨467, true, (127033/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (156527/500000)⟩, ⟨148, true, (343489/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (42923/125000)⟩, ⟨357, true, (156527/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨278, true, (290279/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (3659/12500)⟩, ⟨78, true, (3659/12500)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (57267/500000)⟩, ⟨67, true, (667/6250)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 30, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 74, 76, 77, 79, 81, 82, 83, 84, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 105, 106, 108, 109, 112, 114, 116, 117, 120, 121, 122, 123] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [44, 52, 82, 22, 80, 5], ⟨689, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 49, 82, 22, 86, 1, 60], ⟨457, true, (6763/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [45, 1, 19, 84, 93, 81, 18], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [46, 26, 84, 21, 94, 82, 19], ⟨237, true, (170623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 74, 80, 1, 24, 17, 2], ⟨567, true, (34491/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [46, 67, 79, 1, 92, 29, 48], ⟨78, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [47, 68, 80, 2, 79, 15], ⟨789, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [45, 0, 81, 22, 95, 26, 90], ⟨17, true, (117661/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (117661/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (34491/250000)⟩, ⟨237, true, (170623/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨457, true, (6763/62500)⟩, ⟨689, true, (123529/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 16, 35, 78, 20, 67, 63], ⟨569, true, (36481/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [46, 67, 34, 23, 100, 99, 97], ⟨27, true, (13021/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [47, 68, 35, 24, 82, 46], ⟨357, false, (161597/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [48, 69, 36, 25, 23, 70, 66], ⟨579, true, (59783/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [48, 18, 39, 78, 81, 72, 19], ⟨468, true, (59789/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 69, 38, 26, 82, 73, 20], ⟨478, true, (91233/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [3, 9, 79, 80, 105, 103, 4], ⟨26, true, (53163/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [50, 6, 78, 81, 82, 25], ⟨136, true, (123529/1000000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (123529/1000000)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (91233/500000)⟩, ⟨468, true, (59789/500000)⟩, ⟨579, true, (59783/500000)⟩, ⟨357, false, (161597/250000)⟩, ⟨27, true, (13021/125000)⟩, ⟨569, true, (36481/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [51, 7, 79, 82, 53, 77, 42], ⟨146, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [50, 66, 81, 82, 20, 9, 36], ⟨16, true, (12007/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 71, 20, 76, 108, 106, 3], ⟨27, true, (53487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [50, 70, 5, 77, 91, 55, 47], ⟨357, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [51, 71, 6, 78, 91, 31], ⟨137, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [51, 69, 71, 74, 25, 18, 37], ⟨237, true, (48023/250000)⟩⟩, ⟨.polynomial 37, [106, 14, 78], ⟨15, true, (303661/1000000)⟩⟩, ⟨.polynomial 38, [5, 105, 75], ⟨18, true, (5908/15625)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (5908/15625)⟩, ⟨15, true, (303661/1000000)⟩, ⟨237, true, (48023/250000)⟩, ⟨137, true, (123529/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (12007/62500)⟩, ⟨146, false, (315391/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 39, [21, 100, 94], ⟨234, true, (303661/1000000)⟩⟩, ⟨.polynomial 40, [3, 99, 87], ⟨239, true, (94523/250000)⟩⟩, ⟨.polynomial 41, [92, 91, 21], ⟨357, true, (80991/250000)⟩⟩, ⟨.polynomial 42, [93, 90, 18], ⟨359, true, (73681/200000)⟩⟩, ⟨.polynomial 43, [12, 92, 80], ⟨138, true, (309529/1000000)⟩⟩, ⟨.polynomial 44, [8, 91, 79], ⟨139, true, (309529/1000000)⟩⟩, ⟨.polynomial 45, [94, 93, 29], ⟨389, true, (309529/1000000)⟩⟩, ⟨.polynomial 46, [89, 33, 84], ⟨146, true, (313033/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (313033/1000000)⟩, ⟨389, true, (309529/1000000)⟩, ⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (73681/200000)⟩, ⟨357, true, (80991/250000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, true, (313033/1000000)⟩, ⟨389, true, (309529/1000000)⟩, ⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (73681/200000)⟩, ⟨357, true, (80991/250000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (5908/15625)⟩, ⟨15, true, (303661/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (12007/62500)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (91233/500000)⟩, ⟨468, true, (59789/500000)⟩, ⟨579, true, (59783/500000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (34491/250000)⟩, ⟨457, true, (6763/62500)⟩, ⟨456, true, (27003/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 17, 18, 19, 20, 24, 25, 26, 27, 30, 32, 33, 35, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [55, 14, 48], ⟨148, true, (184233/500000)⟩⟩, ⟨.polynomial 47, [54, 21, 51], ⟨156, true, (80991/250000)⟩⟩, ⟨.polynomial 48, [50, 49, 20], ⟨189, true, (309529/1000000)⟩⟩, ⟨.polynomial 3, [72, 6, 69, 67, 37], ⟨358, true, (29313/250000)⟩⟩, ⟨.polynomial 4, [68, 64, 67, 6, 36], ⟨136, true, (123943/1000000)⟩⟩, ⟨.polynomial 5, [73, 57, 7, 63, 38], ⟨149, true, (29313/250000)⟩⟩, ⟨.polynomial 6, [74, 54, 9, 61, 34], ⟨137, true, (123943/1000000)⟩⟩, ⟨.polynomial 7, [91, 8, 84, 83, 42], ⟨38, true, (27323/250000)⟩⟩]
def state9 : List Endpoint := [⟨38, true, (27323/250000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨189, true, (309529/1000000)⟩, ⟨156, true, (80991/250000)⟩, ⟨148, true, (184233/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [87, 5, 85, 57, 49], ⟨689, true, (123943/1000000)⟩⟩, ⟨.polynomial 9, [80, 10, 79, 68, 47], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 49, [92, 3, 31, 34, 91, 78, 43], ⟨47, true, (26821/200000)⟩⟩, ⟨.polynomial 50, [86, 6, 33, 36, 84, 75, 45], ⟨256, true, (4143/31250)⟩⟩, ⟨.polynomial 13, [12, 71, 62, 77, 67, 72, 43], ⟨467, true, (3313/25000)⟩⟩, ⟨.polynomial 51, [96, 63, 22, 75, 37, 33, 46], ⟨67, true, (133011/1000000)⟩⟩, ⟨.polynomial 17, [21, 64, 88, 76, 39, 1, 48], ⟨267, true, (65639/500000)⟩⟩, ⟨.polynomial 18, [102, 6, 88, 92, 28, 69, 50], ⟨46, true, (117739/1000000)⟩⟩]
def state10 : List Endpoint := [⟨46, true, (117739/1000000)⟩, ⟨267, true, (65639/500000)⟩, ⟨67, true, (133011/1000000)⟩, ⟨467, true, (3313/25000)⟩, ⟨256, true, (4143/31250)⟩, ⟨47, true, (26821/200000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨689, true, (123943/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [102, 6, 97, 86, 27, 67, 56], ⟨257, true, (23567/200000)⟩⟩, ⟨.polynomial 21, [3, 96, 63], ⟨78, true, (319011/1000000)⟩⟩, ⟨.polynomial 22, [4, 96, 63], ⟨69, true, (319011/1000000)⟩⟩, ⟨.polynomial 24, [4, 91, 65], ⟨278, true, (158639/500000)⟩⟩, ⟨.polynomial 52, [5, 91, 65], ⟨269, true, (158639/500000)⟩⟩, ⟨.polynomial 25, [88, 83, 8], ⟨347, true, (7963/25000)⟩⟩, ⟨.polynomial 28, [17, 83, 71], ⟨138, true, (309943/1000000)⟩⟩, ⟨.polynomial 29, [16, 82, 70], ⟨139, true, (309943/1000000)⟩⟩]
def state11 : List Endpoint := [⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨347, true, (7963/25000)⟩, ⟨269, true, (158639/500000)⟩, ⟨278, true, (158639/500000)⟩, ⟨69, true, (319011/1000000)⟩, ⟨78, true, (319011/1000000)⟩, ⟨257, true, (23567/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [85, 84, 15], ⟨389, true, (309943/1000000)⟩⟩, ⟨.polynomial 31, [80, 12, 75], ⟨146, true, (7963/25000)⟩⟩, ⟨.polynomial 34, [74, 73, 16], ⟨189, true, (309943/1000000)⟩⟩, ⟨.polynomial 35, [34], ⟨123, true, (303661/1000000)⟩⟩, ⟨.polynomial 36, [37], ⟨13, true, (303661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [72, 82, 46, 110, 13, 51, 3], ⟨467, true, (27809/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 46, 108, 111, 43, 18, 9], ⟨267, true, (559/4000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [72, 80, 110, 43, 108, 4], ⟨689, true, (61997/500000)⟩⟩]
def state12 : List Endpoint := [⟨689, true, (61997/500000)⟩, ⟨267, true, (559/4000)⟩, ⟨467, true, (27809/200000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨146, true, (7963/25000)⟩, ⟨389, true, (309943/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [51, 78, 111, 18, 114, 53, 89], ⟨456, true, (54287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 1, 14, 112, 121, 109, 39], ⟨236, true, (123249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [74, 24, 112, 16, 122, 110, 40], ⟨237, true, (98381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 102, 108, 1, 18, 40, 56], ⟨567, true, (139967/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [74, 95, 107, 1, 120, 28, 76], ⟨78, false, (317009/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [75, 96, 108, 2, 107, 12], ⟨789, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [75, 53, 110, 111, 49, 27, 20], ⟨67, true, (5627/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [74, 1, 110, 19, 124, 47, 119], ⟨17, true, (123251/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (123251/1000000)⟩, ⟨67, true, (5627/40000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨567, true, (139967/1000000)⟩, ⟨237, true, (98381/500000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (54287/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨17, true, (123251/1000000)⟩, ⟨67, true, (5627/40000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨567, true, (139967/1000000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (54287/500000)⟩, ⟨689, true, (61997/500000)⟩, ⟨267, true, (559/4000)⟩, ⟨467, true, (27809/200000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨146, true, (7963/25000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨347, true, (7963/25000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨156, true, (80991/250000)⟩, ⟨148, true, (184233/500000)⟩, ⟨359, true, (73681/200000)⟩, ⟨357, true, (80991/250000)⟩, ⟨239, true, (94523/250000)⟩, ⟨18, true, (5908/15625)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨457, true, (6763/62500)⟩, ⟨69, false, (1297/2000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 33, 34, 35, 36, 38, 39, 44, 45, 46, 48, 50, 51, 61, 63, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [37, 12, 18, 69, 22, 59, 55], ⟨569, true, (96541/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 59, 17, 16, 23, 60, 56], ⟨579, true, (122221/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [38, 22, 20, 68, 70, 62, 23], ⟨468, true, (30557/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [39, 59, 19, 26, 71, 63, 24], ⟨478, true, (38963/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [30, 8, 69, 70, 92, 90, 31], ⟨26, true, (107069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [40, 4, 68, 71, 72, 18], ⟨136, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [41, 5, 69, 72, 43, 67, 23], ⟨146, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [41, 56, 71, 72, 17, 7, 32], ⟨16, true, (211047/1000000)⟩⟩]
def state14 : List Endpoint := [⟨16, true, (211047/1000000)⟩, ⟨146, false, (630251/1000000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨478, true, (38963/200000)⟩, ⟨468, true, (30557/250000)⟩, ⟨579, true, (122221/1000000)⟩, ⟨569, true, (96541/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 61, 17, 66, 95, 93, 3], ⟨27, true, (21419/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [41, 60, 5, 67, 80, 45, 28], ⟨357, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [42, 61, 6, 68, 80, 24], ⟨137, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [42, 59, 61, 64, 22, 16, 35], ⟨237, true, (105509/500000)⟩⟩, ⟨.polynomial 37, [94, 12, 68], ⟨15, true, (309251/1000000)⟩⟩, ⟨.polynomial 38, [5, 93, 65], ⟨18, true, (397047/1000000)⟩⟩, ⟨.polynomial 53, [15, 93, 62], ⟨69, true, (13067/40000)⟩⟩, ⟨.polynomial 54, [16, 95, 64], ⟨78, true, (13067/40000)⟩⟩]
def state15 : List Endpoint := [⟨78, true, (13067/40000)⟩, ⟨69, true, (13067/40000)⟩, ⟨18, true, (397047/1000000)⟩, ⟨15, true, (309251/1000000)⟩, ⟨237, true, (105509/500000)⟩, ⟨137, true, (61997/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [21, 91, 85], ⟨234, true, (309249/1000000)⟩⟩, ⟨.polynomial 40, [5, 90, 79], ⟨239, true, (198509/500000)⟩⟩, ⟨.polynomial 55, [26, 91, 66], ⟨269, true, (1303/4000)⟩⟩, ⟨.polynomial 56, [27, 93, 68], ⟨278, true, (1303/4000)⟩⟩, ⟨.polynomial 57, [89, 85, 29], ⟨347, true, (65009/200000)⟩⟩, ⟨.polynomial 41, [87, 86, 25], ⟨357, true, (325967/1000000)⟩⟩, ⟨.polynomial 42, [88, 85, 21], ⟨359, true, (189541/500000)⟩⟩, ⟨.polynomial 43, [17, 87, 75], ⟨138, true, (154997/500000)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (154997/500000)⟩, ⟨359, true, (189541/500000)⟩, ⟨357, true, (325967/1000000)⟩, ⟨347, true, (65009/200000)⟩, ⟨278, true, (1303/4000)⟩, ⟨269, true, (1303/4000)⟩, ⟨239, true, (198509/500000)⟩, ⟨234, true, (309249/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 44, [13, 86, 74], ⟨139, true, (154997/500000)⟩⟩, ⟨.polynomial 45, [89, 88, 32], ⟨389, true, (154997/500000)⟩⟩, ⟨.polynomial 46, [84, 35, 79], ⟨146, true, (65009/200000)⟩⟩, ⟨.polynomial 1, [85, 23, 78], ⟨148, true, (76163/200000)⟩⟩, ⟨.polynomial 47, [84, 32, 81], ⟨156, true, (325967/1000000)⟩⟩, ⟨.polynomial 48, [80, 79, 31], ⟨189, true, (154997/500000)⟩⟩, ⟨.polynomial 3, [101, 6, 98, 97, 67], ⟨358, true, (117317/1000000)⟩⟩, ⟨.polynomial 4, [98, 94, 97, 6, 66], ⟨136, true, (124001/1000000)⟩⟩]
def state17 : List Endpoint := [⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨189, true, (154997/500000)⟩, ⟨156, true, (325967/1000000)⟩, ⟨148, true, (76163/200000)⟩, ⟨146, true, (65009/200000)⟩, ⟨389, true, (154997/500000)⟩, ⟨139, true, (154997/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 5, [102, 87, 7, 93, 68], ⟨149, true, (117317/1000000)⟩⟩, ⟨.polynomial 6, [103, 84, 9, 91, 65], ⟨137, true, (124001/1000000)⟩⟩, ⟨.polynomial 7, [118, 8, 112, 111, 72], ⟨38, true, (21869/200000)⟩⟩, ⟨.polynomial 8, [115, 5, 113, 87, 79], ⟨689, true, (124001/1000000)⟩⟩, ⟨.polynomial 9, [109, 10, 108, 98, 77], ⟨789, true, (124001/1000000)⟩⟩, ⟨.polynomial 49, [120, 3, 65, 47, 119, 107, 73], ⟨47, true, (68581/500000)⟩⟩, ⟨.polynomial 50, [114, 6, 44, 49, 113, 105, 75], ⟨256, true, (67911/500000)⟩⟩, ⟨.polynomial 18, [126, 3, 114, 117, 34, 96, 77], ⟨46, true, (117887/1000000)⟩⟩]
def state18 : List Endpoint := [⟨46, true, (117887/1000000)⟩, ⟨256, true, (67911/500000)⟩, ⟨47, true, (68581/500000)⟩, ⟨789, true, (124001/1000000)⟩, ⟨689, true, (124001/1000000)⟩, ⟨38, true, (21869/200000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨46, true, (117887/1000000)⟩, ⟨256, true, (67911/500000)⟩, ⟨47, true, (68581/500000)⟩, ⟨789, true, (124001/1000000)⟩, ⟨689, true, (124001/1000000)⟩, ⟨38, true, (21869/200000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨156, true, (325967/1000000)⟩, ⟨148, true, (76163/200000)⟩, ⟨146, true, (65009/200000)⟩, ⟨359, true, (189541/500000)⟩, ⟨357, true, (325967/1000000)⟩, ⟨347, true, (65009/200000)⟩, ⟨278, true, (1303/4000)⟩, ⟨269, true, (1303/4000)⟩, ⟨239, true, (198509/500000)⟩, ⟨234, true, (309249/1000000)⟩, ⟨78, true, (13067/40000)⟩, ⟨69, true, (13067/40000)⟩, ⟨18, true, (397047/1000000)⟩, ⟨15, true, (309251/1000000)⟩, ⟨237, true, (105509/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (211047/1000000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨468, true, (30557/250000)⟩, ⟨579, true, (122221/1000000)⟩, ⟨17, true, (123251/1000000)⟩, ⟨67, true, (5627/40000)⟩, ⟨78, false, (317009/500000)⟩, ⟨456, true, (54287/500000)⟩, ⟨69, false, (1297/2000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 35, 37, 38, 40, 41, 43, 46, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 19, [91, 3, 87, 77, 26, 60, 49], ⟨257, true, (117869/1000000)⟩⟩, ⟨.polynomial 28, [9, 70, 59], ⟨138, true, (310001/1000000)⟩⟩, ⟨.polynomial 29, [8, 69, 58], ⟨139, true, (310001/1000000)⟩⟩, ⟨.polynomial 30, [72, 71, 7], ⟨389, true, (310001/1000000)⟩⟩, ⟨.polynomial 34, [61, 60, 7], ⟨189, true, (310001/1000000)⟩⟩, ⟨.polynomial 58, [18, 44], ⟨589, true, (32097/200000)⟩⟩, ⟨.polynomial 59, [17, 42], ⟨489, true, (80579/500000)⟩⟩, ⟨.polynomial 35, [26], ⟨123, true, (309249/1000000)⟩⟩]
def state19 : List Endpoint := [⟨123, true, (309249/1000000)⟩, ⟨489, true, (80579/500000)⟩, ⟨589, true, (32097/200000)⟩, ⟨189, true, (310001/1000000)⟩, ⟨389, true, (310001/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨257, true, (117869/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [31], ⟨13, true, (309251/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [61, 71, 40, 96, 9, 43, 21], ⟨467, true, (140389/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [61, 40, 94, 97, 38, 11, 27], ⟨267, true, (28387/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [61, 69, 96, 38, 94, 6], ⟨689, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 66, 96, 44, 100, 46, 76], ⟨457, true, (108289/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [46, 68, 98, 45, 101, 0, 78], ⟨456, true, (27149/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 2, 35, 99, 107, 96, 32], ⟨236, true, (125257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 89, 95, 0, 14, 29, 2], ⟨567, true, (17539/125000)⟩⟩]
def state20 : List Endpoint := [⟨567, true, (17539/125000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (27149/250000)⟩, ⟨457, true, (108289/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨267, true, (28387/200000)⟩, ⟨467, true, (140389/1000000)⟩, ⟨13, true, (309251/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [63, 83, 94, 40, 105, 21, 65], ⟨78, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [64, 84, 95, 41, 94, 13], ⟨789, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [64, 47, 97, 98, 44, 20, 38], ⟨67, true, (142273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 1, 97, 35, 109, 41, 105], ⟨17, true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [63, 32, 28, 94, 33, 84, 81], ⟨569, true, (49773/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 84, 27, 36, 34, 85, 82], ⟨579, true, (61677/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [64, 32, 30, 93, 95, 87, 33], ⟨468, true, (61769/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 85, 29, 37, 96, 88, 34], ⟨478, true, (100019/500000)⟩⟩]
def state21 : List Endpoint := [⟨478, true, (100019/500000)⟩, ⟨468, true, (61769/500000)⟩, ⟨579, true, (61677/500000)⟩, ⟨569, true, (49773/250000)⟩, ⟨17, true, (6263/50000)⟩, ⟨67, true, (142273/1000000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨478, true, (100019/500000)⟩, ⟨468, true, (61769/500000)⟩, ⟨579, true, (61677/500000)⟩, ⟨569, true, (49773/250000)⟩, ⟨17, true, (6263/50000)⟩, ⟨67, true, (142273/1000000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨567, true, (17539/125000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (27149/250000)⟩, ⟨457, true, (108289/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨267, true, (28387/200000)⟩, ⟨467, true, (140389/1000000)⟩, ⟨13, true, (309251/1000000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (80579/500000)⟩, ⟨589, true, (32097/200000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨239, true, (198509/500000)⟩, ⟨18, true, (397047/1000000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 31, 33, 42, 46, 49, 50, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [25, 8, 57, 58, 79, 77, 26], ⟨26, true, (107099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [32, 4, 56, 59, 60, 20], ⟨136, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [33, 5, 57, 60, 35, 55, 23], ⟨146, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [33, 46, 59, 60, 18, 7, 27], ⟨16, true, (217193/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 51, 18, 54, 82, 80, 3], ⟨27, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [34, 50, 5, 55, 68, 37, 27], ⟨357, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [35, 51, 6, 56, 68, 26], ⟨137, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [35, 49, 51, 54, 23, 16, 30], ⟨237, true, (5429/25000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (5429/25000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨16, true, (217193/1000000)⟩, ⟨146, false, (630243/1000000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [82, 12, 57], ⟨15, true, (15563/50000)⟩⟩, ⟨.polynomial 38, [5, 81, 55], ⟨18, true, (403193/1000000)⟩⟩, ⟨.polynomial 53, [15, 81, 52], ⟨69, true, (328273/1000000)⟩⟩, ⟨.polynomial 54, [16, 83, 54], ⟨78, true, (328273/1000000)⟩⟩, ⟨.polynomial 39, [21, 79, 73], ⟨234, true, (311257/1000000)⟩⟩, ⟨.polynomial 40, [5, 78, 67], ⟨239, true, (10079/25000)⟩⟩, ⟨.polynomial 55, [27, 79, 56], ⟨269, true, (65587/200000)⟩⟩, ⟨.polynomial 56, [28, 81, 58], ⟨278, true, (65587/200000)⟩⟩]
def state23 : List Endpoint := [⟨278, true, (65587/200000)⟩, ⟨269, true, (65587/200000)⟩, ⟨239, true, (10079/25000)⟩, ⟨234, true, (311257/1000000)⟩, ⟨78, true, (328273/1000000)⟩, ⟨69, true, (328273/1000000)⟩, ⟨18, true, (403193/1000000)⟩, ⟨15, true, (15563/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [77, 73, 30], ⟨347, true, (326389/1000000)⟩⟩, ⟨.polynomial 41, [75, 74, 25], ⟨357, true, (40789/125000)⟩⟩, ⟨.polynomial 42, [76, 73, 21], ⟨359, true, (96273/250000)⟩⟩, ⟨.polynomial 46, [69, 33, 66], ⟨146, true, (326389/1000000)⟩⟩, ⟨.polynomial 1, [70, 20, 65], ⟨148, true, (193019/500000)⟩⟩, ⟨.polynomial 47, [70, 29, 68], ⟨156, true, (40789/125000)⟩⟩, ⟨.polynomial 49, [97, 15, 33, 37, 96, 84, 54], ⟨47, true, (137881/1000000)⟩⟩, ⟨.polynomial 50, [91, 21, 33, 39, 90, 82, 56], ⟨256, true, (68261/500000)⟩⟩]
def state24 : List Endpoint := [⟨256, true, (68261/500000)⟩, ⟨47, true, (137881/1000000)⟩, ⟨156, true, (40789/125000)⟩, ⟨148, true, (193019/500000)⟩, ⟨146, true, (326389/1000000)⟩, ⟨359, true, (96273/250000)⟩, ⟨357, true, (40789/125000)⟩, ⟨347, true, (326389/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [102, 36, 91, 94, 23, 41, 58], ⟨46, true, (118009/1000000)⟩⟩, ⟨.polynomial 19, [102, 31, 99, 89, 20, 43, 63], ⟨257, true, (117927/1000000)⟩⟩, ⟨.polynomial 35, [13], ⟨123, true, (311257/1000000)⟩⟩, ⟨.polynomial 36, [18], ⟨13, true, (15563/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 77, 32, 102, 3, 38, 8], ⟨467, true, (140611/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [68, 31, 100, 103, 28, 5, 14], ⟨267, true, (142363/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 72, 101, 35, 105, 40, 81], ⟨457, true, (27073/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [38, 74, 103, 36, 106, 0, 83], ⟨456, true, (108597/1000000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨267, true, (142363/1000000)⟩, ⟨467, true, (140611/1000000)⟩, ⟨13, true, (15563/50000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨257, true, (117927/1000000)⟩, ⟨46, true, (118009/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨267, true, (142363/1000000)⟩, ⟨467, true, (140611/1000000)⟩, ⟨13, true, (15563/50000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨257, true, (117927/1000000)⟩, ⟨47, true, (137881/1000000)⟩, ⟨156, true, (40789/125000)⟩, ⟨148, true, (193019/500000)⟩, ⟨146, true, (326389/1000000)⟩, ⟨359, true, (96273/250000)⟩, ⟨357, true, (40789/125000)⟩, ⟨347, true, (326389/1000000)⟩, ⟨278, true, (65587/200000)⟩, ⟨239, true, (10079/25000)⟩, ⟨78, true, (328273/1000000)⟩, ⟨69, true, (328273/1000000)⟩, ⟨18, true, (403193/1000000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨468, true, (61769/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 26, 27, 30, 33, 38, 44, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [34, 25, 17, 65, 72, 63, 15], ⟨236, true, (125909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [34, 57, 62, 0, 7, 13, 2], ⟨567, true, (140371/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [34, 25, 62, 63, 23, 9, 18], ⟨67, true, (142603/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [33, 27, 62, 17, 72, 21, 69], ⟨17, true, (15739/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [33, 14, 26, 60, 15, 51, 48], ⟨569, true, (201769/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 51, 24, 18, 16, 52, 49], ⟨579, true, (15499/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [34, 14, 28, 59, 61, 54, 15], ⟨468, true, (31023/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [35, 52, 26, 19, 62, 55, 16], ⟨478, true, (40419/200000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (40419/200000)⟩, ⟨468, true, (31023/250000)⟩, ⟨579, true, (15499/125000)⟩, ⟨569, true, (201769/1000000)⟩, ⟨17, true, (15739/125000)⟩, ⟨67, true, (142603/1000000)⟩, ⟨567, true, (140371/1000000)⟩, ⟨236, true, (125909/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [28, 6, 60, 61, 80, 78, 29], ⟨26, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [36, 48, 60, 61, 13, 5, 27], ⟨16, true, (219227/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [36, 48, 50, 53, 15, 9, 25], ⟨237, true, (27399/125000)⟩⟩, ⟨.polynomial 37, [78, 7, 56], ⟨15, true, (38989/125000)⟩⟩, ⟨.polynomial 38, [2, 77, 54], ⟨18, true, (405227/1000000)⟩⟩, ⟨.polynomial 53, [10, 77, 51], ⟨69, true, (328603/1000000)⟩⟩, ⟨.polynomial 54, [11, 79, 53], ⟨78, true, (328603/1000000)⟩⟩, ⟨.polynomial 39, [14, 76, 71], ⟨234, true, (311909/1000000)⟩⟩]
def state27 : List Endpoint := [⟨234, true, (311909/1000000)⟩, ⟨78, true, (328603/1000000)⟩, ⟨69, true, (328603/1000000)⟩, ⟨18, true, (405227/1000000)⟩, ⟨15, true, (38989/125000)⟩, ⟨237, true, (27399/125000)⟩, ⟨16, true, (219227/1000000)⟩, ⟨26, true, (1071/10000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 40, [5, 75, 65], ⟨239, true, (50649/125000)⟩⟩, ⟨.polynomial 55, [19, 76, 55], ⟨269, true, (328363/1000000)⟩⟩, ⟨.polynomial 56, [20, 78, 57], ⟨278, true, (328363/1000000)⟩⟩, ⟨.polynomial 57, [75, 71, 22], ⟨347, true, (326611/1000000)⟩⟩, ⟨.polynomial 41, [73, 72, 18], ⟨357, true, (326371/1000000)⟩⟩, ⟨.polynomial 42, [74, 71, 16], ⟨359, true, (387769/1000000)⟩⟩, ⟨.polynomial 46, [68, 25, 65], ⟨146, true, (326611/1000000)⟩⟩, ⟨.polynomial 1, [69, 15, 64], ⟨148, true, (77619/200000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (77619/200000)⟩, ⟨146, true, (326611/1000000)⟩, ⟨359, true, (387769/1000000)⟩, ⟨357, true, (326371/1000000)⟩, ⟨347, true, (326611/1000000)⟩, ⟨278, true, (328363/1000000)⟩, ⟨269, true, (328363/1000000)⟩, ⟨239, true, (50649/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [69, 22, 67], ⟨156, true, (326371/1000000)⟩⟩, ⟨.polynomial 49, [93, 44, 26, 29, 92, 82, 53], ⟨47, true, (13813/100000)⟩⟩, ⟨.polynomial 50, [88, 48, 26, 31, 87, 80, 55], ⟨256, true, (136771/1000000)⟩⟩, ⟨.polynomial 60, [97, 76, 94, 10, 48, 5, 64], ⟨257, true, (118409/1000000)⟩⟩, ⟨.polynomial 61, [99, 70, 89, 15, 19, 4, 59], ⟨46, true, (118463/1000000)⟩⟩, ⟨.polynomial 35, [13], ⟨123, true, (311909/1000000)⟩⟩, ⟨.polynomial 36, [18], ⟨13, true, (38989/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [67, 76, 27, 98, 2, 31, 8], ⟨467, true, (140707/1000000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (140707/1000000)⟩, ⟨13, true, (38989/125000)⟩, ⟨123, true, (311909/1000000)⟩, ⟨46, true, (118463/1000000)⟩, ⟨257, true, (118409/1000000)⟩, ⟨256, true, (136771/1000000)⟩, ⟨47, true, (13813/100000)⟩, ⟨156, true, (326371/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨467, true, (140707/1000000)⟩, ⟨13, true, (38989/125000)⟩, ⟨123, true, (311909/1000000)⟩, ⟨257, true, (118409/1000000)⟩, ⟨256, true, (136771/1000000)⟩, ⟨47, true, (13813/100000)⟩, ⟨156, true, (326371/1000000)⟩, ⟨148, true, (77619/200000)⟩, ⟨146, true, (326611/1000000)⟩, ⟨359, true, (387769/1000000)⟩, ⟨357, true, (326371/1000000)⟩, ⟨347, true, (326611/1000000)⟩, ⟨278, true, (328363/1000000)⟩, ⟨269, true, (328363/1000000)⟩, ⟨239, true, (50649/125000)⟩, ⟨78, true, (328603/1000000)⟩, ⟨69, true, (328603/1000000)⟩, ⟨18, true, (405227/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨468, true, (31023/250000)⟩, ⟨579, true, (15499/125000)⟩, ⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 23, 25, 26, 32, 33, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [36, 20, 64, 67, 18, 4, 13], ⟨267, true, (142459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [36, 28, 17, 66, 72, 64, 15], ⟨236, true, (31531/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [36, 58, 63, 0, 5, 12, 24], ⟨567, true, (140447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 22, 63, 64, 27, 8, 18], ⟨67, true, (35671/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [36, 30, 63, 16, 73, 21, 70], ⟨17, true, (7883/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [36, 13, 30, 61, 14, 52, 49], ⟨569, true, (5071/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 52, 29, 17, 15, 53, 50], ⟨579, true, (31069/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [37, 13, 32, 60, 62, 55, 14], ⟨468, true, (12431/100000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (12431/100000)⟩, ⟨579, true, (31069/250000)⟩, ⟨569, true, (5071/25000)⟩, ⟨17, true, (7883/62500)⟩, ⟨67, true, (35671/250000)⟩, ⟨567, true, (140447/1000000)⟩, ⟨236, true, (31531/250000)⟩, ⟨267, true, (142459/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 53, 31, 18, 63, 56, 15], ⟨478, true, (202881/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [38, 48, 60, 61, 10, 4, 26], ⟨16, true, (219897/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [38, 48, 50, 53, 12, 8, 24], ⟨237, true, (109931/500000)⟩⟩, ⟨.polynomial 37, [78, 6, 56], ⟨15, true, (4877/15625)⟩⟩, ⟨.polynomial 38, [2, 77, 54], ⟨18, true, (405897/1000000)⟩⟩, ⟨.polynomial 53, [9, 77, 51], ⟨69, true, (82171/250000)⟩⟩, ⟨.polynomial 54, [10, 79, 53], ⟨78, true, (82171/250000)⟩⟩, ⟨.polynomial 39, [13, 76, 71], ⟨234, true, (78031/250000)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (78031/250000)⟩, ⟨78, true, (82171/250000)⟩, ⟨69, true, (82171/250000)⟩, ⟨18, true, (405897/1000000)⟩, ⟨15, true, (4877/15625)⟩, ⟨237, true, (109931/500000)⟩, ⟨16, true, (219897/1000000)⟩, ⟨478, true, (202881/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [5, 75, 65], ⟨239, true, (202931/500000)⟩⟩, ⟨.polynomial 55, [16, 76, 55], ⟨269, true, (328459/1000000)⟩⟩, ⟨.polynomial 56, [17, 78, 57], ⟨278, true, (328459/1000000)⟩⟩, ⟨.polynomial 41, [72, 71, 16], ⟨357, true, (326447/1000000)⟩⟩, ⟨.polynomial 42, [73, 70, 14], ⟨359, true, (9721/25000)⟩⟩, ⟨.polynomial 46, [67, 21, 64], ⟨146, true, (326707/1000000)⟩⟩, ⟨.polynomial 1, [68, 13, 63], ⟨148, true, (388881/1000000)⟩⟩, ⟨.polynomial 47, [68, 20, 66], ⟨156, true, (326447/1000000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (326447/1000000)⟩, ⟨148, true, (388881/1000000)⟩, ⟨146, true, (326707/1000000)⟩, ⟨359, true, (9721/25000)⟩, ⟨357, true, (326447/1000000)⟩, ⟨278, true, (328459/1000000)⟩, ⟨269, true, (328459/1000000)⟩, ⟨239, true, (202931/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [92, 47, 46, 25, 91, 81, 54], ⟨47, true, (13821/100000)⟩⟩, ⟨.polynomial 50, [87, 50, 46, 27, 86, 79, 56], ⟨256, true, (34213/250000)⟩⟩, ⟨.polynomial 60, [96, 75, 93, 9, 50, 5, 63], ⟨257, true, (29657/250000)⟩⟩, ⟨.polynomial 35, [11], ⟨123, true, (78031/250000)⟩⟩, ⟨.polynomial 36, [16], ⟨13, true, (4877/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [65, 22, 93, 96, 47, 3, 11], ⟨267, true, (35621/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 57, 16, 95, 101, 93, 13], ⟨236, true, (31549/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 87, 92, 0, 4, 11, 53], ⟨567, true, (17561/125000)⟩⟩]
def state33 : List Endpoint := [⟨567, true, (17561/125000)⟩, ⟨236, true, (31549/250000)⟩, ⟨267, true, (35621/250000)⟩, ⟨13, true, (4877/15625)⟩, ⟨123, true, (78031/250000)⟩, ⟨257, true, (29657/250000)⟩, ⟨256, true, (34213/250000)⟩, ⟨47, true, (13821/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨567, true, (17561/125000)⟩, ⟨236, true, (31549/250000)⟩, ⟨267, true, (35621/250000)⟩, ⟨13, true, (4877/15625)⟩, ⟨123, true, (78031/250000)⟩, ⟨47, true, (13821/100000)⟩, ⟨156, true, (326447/1000000)⟩, ⟨148, true, (388881/1000000)⟩, ⟨146, true, (326707/1000000)⟩, ⟨359, true, (9721/25000)⟩, ⟨357, true, (326447/1000000)⟩, ⟨278, true, (328459/1000000)⟩, ⟨239, true, (202931/500000)⟩, ⟨78, true, (82171/250000)⟩, ⟨18, true, (405897/1000000)⟩, ⟨468, true, (12431/100000)⟩, ⟨457, true, (27073/250000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 24, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [27, 15, 52, 53, 18, 5, 13], ⟨67, true, (142707/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [27, 21, 52, 12, 61, 15, 58], ⟨17, true, (126199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [27, 10, 21, 50, 11, 42, 39], ⟨569, true, (25409/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [27, 9, 22, 49, 50, 44, 10], ⟨468, true, (62197/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [28, 42, 21, 14, 51, 45, 11], ⟨478, true, (203199/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [28, 37, 49, 50, 8, 3, 19], ⟨16, true, (110059/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [28, 37, 39, 42, 10, 7, 18], ⟨237, true, (220083/1000000)⟩⟩, ⟨.polynomial 37, [65, 5, 45], ⟨15, true, (312199/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (312199/1000000)⟩, ⟨237, true, (220083/1000000)⟩, ⟨16, true, (110059/500000)⟩, ⟨478, true, (203199/1000000)⟩, ⟨468, true, (62197/500000)⟩, ⟨569, true, (25409/125000)⟩, ⟨17, true, (126199/1000000)⟩, ⟨67, true, (142707/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 38, [2, 64, 43], ⟨18, true, (203059/500000)⟩⟩, ⟨.polynomial 53, [8, 64, 40], ⟨69, true, (328707/1000000)⟩⟩, ⟨.polynomial 54, [9, 66, 42], ⟨78, true, (328707/1000000)⟩⟩, ⟨.polynomial 40, [4, 62, 53], ⟨239, true, (406083/1000000)⟩⟩, ⟨.polynomial 56, [14, 64, 44], ⟨278, true, (82121/250000)⟩⟩, ⟨.polynomial 41, [59, 58, 13], ⟨357, true, (40811/125000)⟩⟩, ⟨.polynomial 42, [60, 57, 11], ⟨359, true, (48659/125000)⟩⟩, ⟨.polynomial 1, [54, 10, 49], ⟨148, true, (389199/1000000)⟩⟩]
def state35 : List Endpoint := [⟨148, true, (389199/1000000)⟩, ⟨359, true, (48659/125000)⟩, ⟨357, true, (40811/125000)⟩, ⟨278, true, (82121/250000)⟩, ⟨239, true, (406083/1000000)⟩, ⟨78, true, (328707/1000000)⟩, ⟨69, true, (328707/1000000)⟩, ⟨18, true, (203059/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 47, [54, 16, 52], ⟨156, true, (40811/125000)⟩⟩, ⟨.polynomial 49, [76, 34, 33, 20, 75, 66, 41], ⟨47, true, (138237/1000000)⟩⟩, ⟨.polynomial 60, [79, 60, 76, 6, 36, 3, 48], ⟨257, true, (118711/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (312199/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 41, 10, 76, 82, 74, 8], ⟨236, true, (126219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 69, 74, 0, 2, 7, 37], ⟨567, true, (70253/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [49, 18, 74, 75, 40, 4, 11], ⟨67, true, (71357/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [49, 43, 74, 10, 83, 14, 80], ⟨17, true, (126223/1000000)⟩⟩]
def state36 : List Endpoint := [⟨17, true, (126223/1000000)⟩, ⟨67, true, (71357/500000)⟩, ⟨567, true, (70253/500000)⟩, ⟨236, true, (126219/1000000)⟩, ⟨13, true, (312199/1000000)⟩, ⟨257, true, (118711/1000000)⟩, ⟨47, true, (138237/1000000)⟩, ⟨156, true, (40811/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨17, true, (126223/1000000)⟩, ⟨67, true, (71357/500000)⟩, ⟨567, true, (70253/500000)⟩, ⟨13, true, (312199/1000000)⟩, ⟨156, true, (40811/125000)⟩, ⟨148, true, (389199/1000000)⟩, ⟨357, true, (40811/125000)⟩, ⟨457, true, (27073/250000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨135, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 4, 7, 8, 10, 40, 41, 42, 43, 48, 51, 56, 58, 59, 60, 62, 63, 65, 66, 70, 71, 73, 74, 76, 77, 80, 82, 83] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [11, 4, 10, 21, 22, 19, 5], ⟨468, true, (31107/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [12, 18, 9, 7, 23, 20, 6], ⟨478, true, (50833/250000)⟩⟩, ⟨.polynomial 37, [30, 2, 19], ⟨15, true, (312223/1000000)⟩⟩, ⟨.polynomial 54, [4, 30, 16], ⟨78, true, (164357/500000)⟩⟩, ⟨.polynomial 1, [22, 2, 18], ⟨148, true, (97333/250000)⟩⟩, ⟨.polynomial 47, [22, 7, 21], ⟨156, true, (163253/500000)⟩⟩, ⟨.polynomial 49, [35, 14, 13, 9, 34, 29, 17], ⟨47, true, (69123/500000)⟩⟩, ⟨.polynomial 36, [4], ⟨13, true, (312223/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (312223/1000000)⟩, ⟨47, true, (69123/500000)⟩, ⟨156, true, (163253/500000)⟩, ⟨148, true, (97333/250000)⟩, ⟨78, true, (164357/500000)⟩, ⟨15, true, (312223/1000000)⟩, ⟨478, true, (50833/250000)⟩, ⟨468, true, (31107/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [20, 7, 33, 34, 17, 1, 4], ⟨67, true, (35679/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [20, 3, 19, 30, 31, 28, 4], ⟨468, true, (62221/500000)⟩⟩, ⟨.polynomial 54, [1, 37, 23], ⟨78, true, (82179/250000)⟩⟩, ⟨.polynomial 49, [40, 19, 18, 3, 39, 34, 22], ⟨47, true, (138249/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [24, 2, 37, 38, 21, 0, 1], ⟨67, true, (142717/1000000)⟩⟩, ⟨.polynomial 54, [0, 40, 26], ⟨78, true, (328717/1000000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (328717/1000000)⟩, ⟨67, true, (142717/1000000)⟩, ⟨47, true, (138249/1000000)⟩, ⟨78, true, (82179/250000)⟩, ⟨468, true, (62221/500000)⟩, ⟨67, true, (35679/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-328717/1000000),[])]
def factor2 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
namespace CoordinateRelation4
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation4
def factor4 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation5
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation5
def factor5 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation6
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation6
def factor6 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation7
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation7
def factor7 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (328717/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((328717/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation4.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation4.rel.index facts true).getD [] = (CoordinateRelation4.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation4.rel.terms) hs (by decide +kernel) hr
    unfold factor4
    norm_num [CoordinateRelation4.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation5.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation5.rel.index facts true).getD [] = (CoordinateRelation5.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation5.rel.terms) hs (by decide +kernel) hr
    unfold factor5
    norm_num [CoordinateRelation5.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation6.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation6.rel.index facts true).getD [] = (CoordinateRelation6.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation6.rel.terms) hs (by decide +kernel) hr
    unfold factor6
    norm_num [CoordinateRelation6.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation7.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation7.rel.index facts true).getD [] = (CoordinateRelation7.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.rel.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(7727/20000)), ((31/251),(386201/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((453399/1000000),(156699/200000)), ((43301/200000),(12923/25000)), ((43301/200000),(516883/1000000)), ((90683/200000),(156699/200000)), ((163501/200000),1), ((31/251),(153259841/502000000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(7727/20000)), ((31/251),(386201/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((28333/62500),(156699/200000)), ((43301/200000),(517243/1000000)), ((43301/200000),(258579/500000)), ((90671/200000),(156699/200000)), ((163501/200000),1), ((31/251),(153259841/502000000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,1,false,(386201/1000000)⟩, ⟨1,9,true,(226111/500000)⟩, ⟨2,8,false,(262683/500000)⟩, ⟨3,7,false,(105063/200000)⟩, ⟨4,8,false,(258579/500000)⟩, ⟨5,7,false,(517243/1000000)⟩, ⟨6,6,true,(28333/62500)⟩, ⟨7,9,true,(90671/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨4,8,false,(516897/1000000)⟩, ⟨5,7,false,(64617/125000)⟩, ⟨6,6,true,(453399/1000000)⟩, ⟨7,9,true,(90683/200000)⟩, ⟨4,8,false,(516883/1000000)⟩, ⟨5,7,false,(12923/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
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
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-132038932323/5020000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4783835761/40000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1561930649529/10040000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-7266352654189/100400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-41441213/787512500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-23926985487/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1323864186033/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1291253185641599/25200400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-1816358277479/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-39071334222379/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-1197/62500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3725408352777/50200000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2030948156051/25100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((50780238931/627500000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-9317695506217/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨138, false, (57259447774087/100400000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨25, false, (2889641063123/5020000000000)⟩, ⟨24, false, (2889733443123/5020000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨569, true, (241443122877/2510000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (40877614225913/100400000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨478, true, (48390287261493/502000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (23926985487/200000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨37, true, (4783835761/40000000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (7435033310063787/12600200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((7435033310063787/12600200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (23151871415331/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((23151871415331/50200000000000))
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
    cap_seed hs (3,8,9) true (14865955043095837/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((14865955043095837/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (11572763717379/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((11572763717379/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (28640366379537/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((28640366379537/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (57259447774087/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((57259447774087/100400000000000))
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
    cap_seed hs (2,1,8) false (101551055071/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((101551055071/126002000000))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,9) true (50778604921/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((50778604921/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (2889641063123/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((2889641063123/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (2889733443123/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((2889733443123/5020000000000))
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
    floor_seed hs (5,8,9) false (10081309722119723/63001000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-10081309722119723/63001000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,6,9) false (241443122877/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-241443122877/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (40877614225913/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-40877614225913/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,8,9) false (20185740579080761/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 true
              [(1,[10, 13]), (-1,[3, 10]), (-1,[13]), (-1,[11, 12]), (1,[11]), (1,[3, 12])] ((-20185740579080761/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (48390287261493/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-48390287261493/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (20428164620463/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-20428164620463/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,6) false (23926985487/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-23926985487/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11595970019/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11595970019/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (54728882402113/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-54728882402113/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (231896213/1260020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-231896213/1260020000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (4783835761/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4783835761/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(1,[67, 389]), (-1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (1,[46, 128]), (-1,[26, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [83, 72, 46], ⟨39, true, (61119/200000)⟩⟩, ⟨.polynomial 1, [65, 64, 30], ⟨128, true, (152817/500000)⟩⟩, ⟨.polynomial 2, [55, 49, 34], ⟨359, true, (17637/62500)⟩⟩, ⟨.polynomial 3, [8, 49, 29], ⟨137, false, (192263/500000)⟩⟩, ⟨.polynomial 4, [42, 41, 31], ⟨148, true, (141197/500000)⟩⟩, ⟨.polynomial 5, [97, 86, 94, 89, 26], ⟨13, true, (131679/1000000)⟩⟩, ⟨.polynomial 6, [98, 72, 95, 76, 28], ⟨123, true, (5267/40000)⟩⟩, ⟨.polynomial 7, [66, 58, 63, 61, 16], ⟨358, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (2259/20000)⟩, ⟨123, true, (5267/40000)⟩, ⟨13, true, (131679/1000000)⟩, ⟨148, true, (141197/500000)⟩, ⟨137, false, (192263/500000)⟩, ⟨359, true, (17637/62500)⟩, ⟨128, true, (152817/500000)⟩, ⟨39, true, (61119/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 55, 61, 58, 15], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [67, 42, 59, 53, 17], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [68, 37, 61, 48, 12], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [97, 56, 82, 80, 21], ⟨38, true, (4231/40000)⟩⟩, ⟨.polynomial 12, [86, 37, 83, 41, 28], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [98, 38, 88, 73, 28], ⟨129, true, (4231/40000)⟩⟩, ⟨.polynomial 14, [75, 59, 74, 60, 27], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 15, [61, 105, 76, 99, 83, 95, 32], ⟨237, true, (13943/100000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨129, true, (4231/40000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 107, 90, 82, 92, 81, 28], ⟨16, true, (13943/100000)⟩⟩, ⟨.polynomial 17, [99, 6, 59, 11, 97, 75, 25], ⟨47, true, (112841/1000000)⟩⟩, ⟨.polynomial 18, [85, 9, 61, 11, 83, 72, 27], ⟨256, true, (112843/1000000)⟩⟩, ⟨.polynomial 19, [43, 18, 92, 66, 93, 65, 22], ⟨67, true, (106823/1000000)⟩⟩, ⟨.polynomial 20, [59, 66, 50, 75, 58, 67, 25], ⟨467, true, (31743/250000)⟩⟩, ⟨.polynomial 21, [59, 66, 48, 76, 16, 67, 26], ⟨478, true, (31569/200000)⟩⟩, ⟨.polynomial 22, [45, 20, 83, 51, 84, 49, 22], ⟨267, true, (267/2500)⟩⟩, ⟨.polynomial 23, [76, 50, 72, 57, 75, 52, 29], ⟨567, true, (63527/500000)⟩⟩]
def state2 : List Endpoint := [⟨567, true, (63527/500000)⟩, ⟨267, true, (267/2500)⟩, ⟨478, true, (31569/200000)⟩, ⟨467, true, (31743/250000)⟩, ⟨67, true, (106823/1000000)⟩, ⟨256, true, (112843/1000000)⟩, ⟨47, true, (112841/1000000)⟩, ⟨16, true, (13943/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 49, 71, 58, 21, 53, 30], ⟨569, true, (31581/200000)⟩⟩, ⟨.polynomial 25, [116, 12, 90, 96, 113, 61, 35], ⟨46, true, (114553/1000000)⟩⟩, ⟨.polynomial 26, [116, 11, 106, 86, 113, 57, 41], ⟨257, true, (57267/500000)⟩⟩, ⟨.polynomial 27, [10, 101, 56], ⟨18, true, (32543/100000)⟩⟩, ⟨.polynomial 28, [8, 102, 52], ⟨78, true, (292823/1000000)⟩⟩, ⟨.polynomial 29, [9, 101, 52], ⟨69, true, (292823/1000000)⟩⟩, ⟨.polynomial 30, [14, 91, 76], ⟨239, true, (32543/100000)⟩⟩, ⟨.polynomial 31, [8, 94, 55], ⟨278, true, (183/625)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (183/625)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (292823/1000000)⟩, ⟨78, true, (292823/1000000)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (57267/500000)⟩, ⟨46, true, (114553/1000000)⟩, ⟨569, true, (31581/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [9, 93, 55], ⟨269, true, (183/625)⟩⟩, ⟨.polynomial 33, [90, 82, 12], ⟨347, true, (78243/250000)⟩⟩, ⟨.polynomial 34, [87, 83, 10], ⟨357, true, (156527/500000)⟩⟩, ⟨.polynomial 35, [88, 82, 10], ⟨359, true, (68781/200000)⟩⟩, ⟨.polynomial 36, [27, 84, 65], ⟨138, true, (306173/1000000)⟩⟩, ⟨.polynomial 37, [26, 83, 63], ⟨139, true, (306173/1000000)⟩⟩, ⟨.polynomial 38, [86, 85, 25], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 39, [77, 18, 69], ⟨146, true, (78243/250000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (68781/200000)⟩, ⟨357, true, (156527/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨269, true, (183/625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [78, 18, 67], ⟨148, true, (68769/200000)⟩⟩, ⟨.polynomial 41, [76, 17, 71], ⟨156, true, (156527/500000)⟩⟩, ⟨.polynomial 42, [69, 68, 27], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 43, [113], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 44, [125], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 45, [103], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [65, 84, 123, 28, 124, 86, 79], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 82, 124, 127, 21, 90, 7], ⟨467, true, (127033/1000000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (127033/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (156527/500000)⟩, ⟨148, true, (68769/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨467, true, (127033/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (156527/500000)⟩, ⟨148, true, (68769/200000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (68781/200000)⟩, ⟨357, true, (156527/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨269, true, (183/625)⟩, ⟨278, true, (183/625)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (292823/1000000)⟩, ⟨78, true, (292823/1000000)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (57267/500000)⟩, ⟨67, true, (106823/1000000)⟩, ⟨256, true, (112843/1000000)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨129, true, (4231/40000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨137, false, (192263/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29, 31, 33, 34, 36, 37, 38, 39, 40, 44, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 71, 72, 74, 75, 76, 77, 78, 79, 81, 83, 84, 86, 88, 89, 92, 94, 95, 96, 97, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 117, 119, 120, 122, 123, 127, 128, 130, 132, 133, 134, 136, 137, 138, 139, 140] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 1, 86, 90, 95, 23, 15], ⟨267, true, (2479/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [49, 58, 88, 25, 89, 48], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [50, 59, 89, 26, 95, 28, 44], ⟨269, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [51, 60, 90, 27, 94, 69, 68], ⟨456, true, (27003/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [52, 61, 91, 28, 89, 9], ⟨689, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 57, 91, 27, 96, 1, 69], ⟨457, true, (6763/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 1, 24, 93, 105, 90, 23], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 32, 93, 26, 106, 91, 24], ⟨237, true, (170651/1000000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (170651/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨457, true, (6763/62500)⟩, ⟨689, true, (123529/1000000)⟩, ⟨456, true, (27003/250000)⟩, ⟨269, false, (158613/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨267, true, (2479/20000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [54, 83, 89, 1, 29, 21, 2], ⟨567, true, (34491/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [54, 76, 88, 1, 103, 36, 56], ⟨78, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [55, 77, 89, 2, 94, 52], ⟨278, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [56, 78, 90, 3, 89, 20], ⟨789, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 64, 91, 11, 95, 8, 76], ⟨457, true, (27137/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 66, 93, 12, 96, 0, 78], ⟨456, true, (1692/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [56, 2, 93, 30, 110, 34, 102], ⟨17, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [56, 23, 45, 90, 27, 79, 75], ⟨569, true, (182591/1000000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (182591/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨456, true, (1692/15625)⟩, ⟨457, true, (27137/250000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨278, false, (1297/2000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (34491/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [57, 79, 44, 30, 115, 114, 112], ⟨27, true, (13021/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [58, 80, 45, 31, 94, 57], ⟨357, false, (161597/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [59, 81, 46, 32, 30, 82, 78], ⟨579, true, (59811/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [59, 25, 49, 90, 93, 84, 26], ⟨468, true, (23923/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [60, 81, 48, 33, 94, 85, 27], ⟨478, true, (182593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [3, 12, 91, 92, 120, 118, 4], ⟨26, true, (53163/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [61, 6, 90, 93, 94, 32], ⟨136, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [62, 7, 91, 94, 64, 89, 52], ⟨146, false, (315391/500000)⟩⟩]
def state8 : List Endpoint := [⟨146, false, (315391/500000)⟩, ⟨136, true, (123529/1000000)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (182593/1000000)⟩, ⟨468, true, (23923/200000)⟩, ⟨579, true, (59811/500000)⟩, ⟨357, false, (161597/250000)⟩, ⟨27, true, (13021/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, false, (315391/500000)⟩, ⟨136, true, (123529/1000000)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (182593/1000000)⟩, ⟨468, true, (23923/200000)⟩, ⟨579, true, (59811/500000)⟩, ⟨569, true, (182591/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨456, true, (1692/15625)⟩, ⟨457, true, (27137/250000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (34491/250000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨467, true, (127033/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨18, true, (32543/100000)⟩, ⟨358, true, (2259/20000)⟩, ⟨137, false, (192263/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 15, 17, 19, 24, 26, 27, 28, 35, 41, 44, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [30, 6, 59, 62, 31, 51], ⟨156, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [29, 45, 61, 62, 18, 8, 22], ⟨16, true, (12007/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 51, 17, 56, 90, 88, 4], ⟨27, true, (53487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [29, 49, 6, 57, 35, 68], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [30, 50, 7, 58, 72, 35, 26], ⟨357, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [31, 51, 8, 59, 72, 24], ⟨137, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [31, 49, 51, 55, 24, 19, 26], ⟨237, true, (48023/250000)⟩⟩, ⟨.polynomial 46, [88, 14, 59], ⟨15, true, (303661/1000000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (303661/1000000)⟩, ⟨237, true, (48023/250000)⟩, ⟨137, true, (123529/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (12007/62500)⟩, ⟨156, false, (1297/2000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [6, 86, 56], ⟨18, true, (5908/15625)⟩⟩, ⟨.polynomial 48, [22, 81, 75], ⟨234, true, (303661/1000000)⟩⟩, ⟨.polynomial 49, [3, 80, 68], ⟨239, true, (94523/250000)⟩⟩, ⟨.polynomial 50, [73, 72, 23], ⟨357, true, (80991/250000)⟩⟩, ⟨.polynomial 2, [74, 71, 18], ⟨359, true, (368591/1000000)⟩⟩, ⟨.polynomial 51, [14, 73, 61], ⟨138, true, (309529/1000000)⟩⟩, ⟨.polynomial 3, [8, 72, 59], ⟨139, true, (309529/1000000)⟩⟩, ⟨.polynomial 52, [75, 74, 29], ⟨389, true, (309529/1000000)⟩⟩]
def state10 : List Endpoint := [⟨389, true, (309529/1000000)⟩, ⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (368591/1000000)⟩, ⟨357, true, (80991/250000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (5908/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 53, [70, 31, 65], ⟨146, true, (313033/1000000)⟩⟩, ⟨.polynomial 4, [71, 20, 63], ⟨148, true, (368593/1000000)⟩⟩, ⟨.polynomial 54, [70, 30, 67], ⟨156, true, (80991/250000)⟩⟩, ⟨.polynomial 55, [65, 64, 29], ⟨189, true, (309529/1000000)⟩⟩, ⟨.polynomial 7, [88, 6, 85, 83, 52], ⟨358, true, (29313/250000)⟩⟩, ⟨.polynomial 8, [84, 80, 83, 6, 51], ⟨136, true, (123943/1000000)⟩⟩, ⟨.polynomial 9, [89, 73, 7, 79, 53], ⟨149, true, (29313/250000)⟩⟩, ⟨.polynomial 10, [90, 69, 9, 77, 49], ⟨137, true, (123943/1000000)⟩⟩]
def state11 : List Endpoint := [⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨189, true, (309529/1000000)⟩, ⟨156, true, (80991/250000)⟩, ⟨148, true, (368593/1000000)⟩, ⟨146, true, (313033/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [109, 8, 100, 99, 57], ⟨38, true, (27323/250000)⟩⟩, ⟨.polynomial 12, [103, 5, 101, 73, 64], ⟨689, true, (123943/1000000)⟩⟩, ⟨.polynomial 13, [110, 6, 105, 95, 64], ⟨129, true, (27323/250000)⟩⟩, ⟨.polynomial 14, [97, 11, 96, 85, 63], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 17, [110, 4, 37, 45, 109, 95, 59], ⟨47, true, (134213/1000000)⟩⟩, ⟨.polynomial 18, [103, 7, 37, 47, 101, 92, 61], ⟨256, true, (134133/1000000)⟩⟩, ⟨.polynomial 20, [13, 88, 79, 94, 84, 89, 59], ⟨467, true, (3313/25000)⟩⟩, ⟨.polynomial 56, [114, 80, 23, 92, 48, 43, 62], ⟨67, true, (133011/1000000)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (133011/1000000)⟩, ⟨467, true, (3313/25000)⟩, ⟨256, true, (134133/1000000)⟩, ⟨47, true, (134213/1000000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨689, true, (123943/1000000)⟩, ⟨38, true, (27323/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 57, [22, 81, 105, 93, 50, 1, 64], ⟨267, true, (65639/500000)⟩⟩, ⟨.polynomial 25, [121, 7, 105, 109, 35, 86, 66], ⟨46, true, (117739/1000000)⟩⟩, ⟨.polynomial 26, [121, 6, 115, 103, 31, 84, 72], ⟨257, true, (23567/200000)⟩⟩, ⟨.polynomial 28, [3, 113, 79], ⟨78, true, (319011/1000000)⟩⟩, ⟨.polynomial 29, [4, 113, 79], ⟨69, true, (319011/1000000)⟩⟩, ⟨.polynomial 31, [4, 108, 81], ⟨278, true, (158639/500000)⟩⟩, ⟨.polynomial 32, [5, 108, 81], ⟨269, true, (158639/500000)⟩⟩, ⟨.polynomial 33, [105, 100, 8], ⟨347, true, (7963/25000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (7963/25000)⟩, ⟨269, true, (158639/500000)⟩, ⟨278, true, (158639/500000)⟩, ⟨69, true, (319011/1000000)⟩, ⟨78, true, (319011/1000000)⟩, ⟨257, true, (23567/200000)⟩, ⟨46, true, (117739/1000000)⟩, ⟨267, true, (65639/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [18, 100, 88], ⟨138, true, (309943/1000000)⟩⟩, ⟨.polynomial 37, [17, 99, 86], ⟨139, true, (309943/1000000)⟩⟩, ⟨.polynomial 38, [102, 101, 16], ⟨389, true, (309943/1000000)⟩⟩, ⟨.polynomial 39, [97, 12, 92], ⟨146, true, (7963/25000)⟩⟩, ⟨.polynomial 42, [90, 89, 16], ⟨189, true, (309943/1000000)⟩⟩, ⟨.polynomial 43, [35], ⟨123, true, (303661/1000000)⟩⟩, ⟨.polynomial 44, [38], ⟨13, true, (303661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [88, 99, 54, 128, 13, 55, 3], ⟨467, true, (139243/1000000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (139243/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨146, true, (7963/25000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨467, true, (139243/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨146, true, (7963/25000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨347, true, (7963/25000)⟩, ⟨269, true, (158639/500000)⟩, ⟨278, true, (158639/500000)⟩, ⟨69, true, (319011/1000000)⟩, ⟨78, true, (319011/1000000)⟩, ⟨257, true, (23567/200000)⟩, ⟨67, true, (133011/1000000)⟩, ⟨256, true, (134133/1000000)⟩, ⟨47, true, (134213/1000000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨38, true, (27323/250000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨156, true, (80991/250000)⟩, ⟨148, true, (368593/1000000)⟩, ⟨359, true, (368591/1000000)⟩, ⟨357, true, (80991/250000)⟩, ⟨239, true, (94523/250000)⟩, ⟨18, true, (5908/15625)⟩, ⟨357, false, (315391/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (12007/62500)⟩, ⟨156, false, (1297/2000)⟩, ⟨26, true, (53163/500000)⟩, ⟨468, true, (23923/200000)⟩, ⟨579, true, (59811/500000)⟩, ⟨457, true, (27137/250000)⟩, ⟨78, false, (158613/250000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (192263/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 35, 36, 37, 39, 43, 44, 45, 46, 47, 50, 52, 53, 57, 59, 64, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134, 135, 136, 137] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [57, 37, 92, 96, 35, 15, 9], ⟨267, true, (139969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [57, 66, 94, 34, 99, 19, 51], ⟨269, false, (317009/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [58, 67, 95, 35, 93, 5], ⟨689, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [42, 64, 96, 17, 100, 41, 76], ⟨456, true, (6789/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 1, 15, 97, 107, 94, 32], ⟨236, true, (123249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 22, 97, 17, 108, 95, 33], ⟨237, true, (98381/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 88, 94, 1, 19, 33, 44], ⟨567, true, (140211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [60, 82, 93, 1, 106, 26, 62], ⟨78, false, (317009/500000)⟩⟩]
def state15 : List Endpoint := [⟨78, false, (317009/500000)⟩, ⟨567, true, (140211/1000000)⟩, ⟨237, true, (98381/500000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (6789/62500)⟩, ⟨689, true, (61997/500000)⟩, ⟨269, false, (317009/500000)⟩, ⟨267, true, (139969/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [61, 83, 94, 2, 93, 13], ⟨789, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 45, 96, 97, 41, 25, 21], ⟨67, true, (14069/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 70, 96, 9, 99, 6, 82], ⟨457, true, (13581/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [61, 2, 97, 21, 111, 40, 105], ⟨17, true, (123251/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [61, 16, 34, 94, 38, 84, 80], ⟨569, true, (3863/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [62, 84, 33, 21, 39, 85, 81], ⟨579, true, (122241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [62, 38, 36, 93, 95, 87, 39], ⟨468, true, (122241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [63, 84, 35, 42, 96, 88, 40], ⟨478, true, (97431/500000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (97431/500000)⟩, ⟨468, true, (122241/1000000)⟩, ⟨579, true, (122241/1000000)⟩, ⟨569, true, (3863/20000)⟩, ⟨17, true, (123251/1000000)⟩, ⟨457, true, (13581/125000)⟩, ⟨67, true, (14069/100000)⟩, ⟨789, true, (61997/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [46, 9, 94, 95, 119, 117, 48], ⟨26, true, (107069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [64, 4, 93, 96, 97, 23], ⟨136, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [65, 5, 94, 97, 67, 92, 39], ⟨146, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [65, 80, 96, 97, 20, 7, 48], ⟨16, true, (211047/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 86, 20, 91, 122, 120, 3], ⟨27, true, (21419/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [65, 84, 5, 92, 105, 69, 44], ⟨357, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [66, 85, 6, 93, 105, 29], ⟨137, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [66, 83, 85, 89, 25, 18, 51], ⟨237, true, (105509/500000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (105509/500000)⟩, ⟨137, true, (61997/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (211047/1000000)⟩, ⟨146, false, (630251/1000000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨237, true, (105509/500000)⟩, ⟨137, true, (61997/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (211047/1000000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨478, true, (97431/500000)⟩, ⟨468, true, (122241/1000000)⟩, ⟨579, true, (122241/1000000)⟩, ⟨569, true, (3863/20000)⟩, ⟨17, true, (123251/1000000)⟩, ⟨457, true, (13581/125000)⟩, ⟨67, true, (14069/100000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨567, true, (140211/1000000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (6789/62500)⟩, ⟨689, true, (61997/500000)⟩, ⟨267, true, (139969/1000000)⟩, ⟨467, true, (139243/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (192263/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (14865955043095837/25200400000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (10081309722119723/63001000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (20185740579080761/126002000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 55, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [82, 11, 55], ⟨15, true, (309251/1000000)⟩⟩, ⟨.polynomial 47, [5, 80, 52], ⟨18, true, (397047/1000000)⟩⟩, ⟨.polynomial 58, [15, 80, 48], ⟨69, true, (32669/100000)⟩⟩, ⟨.polynomial 59, [16, 82, 50], ⟨78, true, (32669/100000)⟩⟩, ⟨.polynomial 48, [21, 78, 72], ⟨234, true, (309249/1000000)⟩⟩, ⟨.polynomial 49, [5, 77, 66], ⟨239, true, (198509/500000)⟩⟩, ⟨.polynomial 60, [26, 78, 52], ⟨269, true, (325969/1000000)⟩⟩, ⟨.polynomial 61, [27, 80, 54], ⟨278, true, (325969/1000000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (325969/1000000)⟩, ⟨269, true, (325969/1000000)⟩, ⟨239, true, (198509/500000)⟩, ⟨234, true, (309249/1000000)⟩, ⟨78, true, (32669/100000)⟩, ⟨69, true, (32669/100000)⟩, ⟨18, true, (397047/1000000)⟩, ⟨15, true, (309251/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 62, [76, 72, 29], ⟨347, true, (325243/1000000)⟩⟩, ⟨.polynomial 50, [74, 73, 25], ⟨357, true, (326211/1000000)⟩⟩, ⟨.polynomial 2, [75, 72, 20], ⟨359, true, (7583/20000)⟩⟩, ⟨.polynomial 51, [16, 74, 62], ⟨138, true, (154997/500000)⟩⟩, ⟨.polynomial 3, [13, 73, 60], ⟨139, true, (154997/500000)⟩⟩, ⟨.polynomial 52, [76, 75, 32], ⟨389, true, (154997/500000)⟩⟩, ⟨.polynomial 53, [71, 35, 66], ⟨146, true, (325243/1000000)⟩⟩, ⟨.polynomial 4, [72, 22, 64], ⟨148, true, (190431/500000)⟩⟩]
def state19 : List Endpoint := [⟨148, true, (190431/500000)⟩, ⟨146, true, (325243/1000000)⟩, ⟨389, true, (154997/500000)⟩, ⟨139, true, (154997/500000)⟩, ⟨138, true, (154997/500000)⟩, ⟨359, true, (7583/20000)⟩, ⟨357, true, (326211/1000000)⟩, ⟨347, true, (325243/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [71, 32, 68], ⟨156, true, (326211/1000000)⟩⟩, ⟨.polynomial 55, [66, 65, 31], ⟨189, true, (154997/500000)⟩⟩, ⟨.polynomial 7, [88, 6, 85, 84, 53], ⟨358, true, (117317/1000000)⟩⟩, ⟨.polynomial 8, [85, 81, 84, 6, 52], ⟨136, true, (124001/1000000)⟩⟩, ⟨.polynomial 9, [89, 74, 7, 80, 54], ⟨149, true, (117317/1000000)⟩⟩, ⟨.polynomial 10, [90, 70, 9, 78, 51], ⟨137, true, (124001/1000000)⟩⟩, ⟨.polynomial 11, [107, 8, 99, 98, 58], ⟨38, true, (21869/200000)⟩⟩, ⟨.polynomial 12, [102, 5, 100, 74, 65], ⟨689, true, (124001/1000000)⟩⟩]
def state20 : List Endpoint := [⟨689, true, (124001/1000000)⟩, ⟨38, true, (21869/200000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨189, true, (154997/500000)⟩, ⟨156, true, (326211/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [108, 6, 104, 95, 65], ⟨129, true, (21869/200000)⟩⟩, ⟨.polynomial 14, [97, 11, 96, 86, 64], ⟨789, true, (124001/1000000)⟩⟩, ⟨.polynomial 17, [109, 4, 38, 48, 108, 95, 60], ⟨47, true, (68657/500000)⟩⟩, ⟨.polynomial 18, [102, 7, 45, 50, 101, 93, 62], ⟨256, true, (34327/250000)⟩⟩, ⟨.polynomial 25, [116, 4, 102, 105, 34, 84, 64], ⟨46, true, (117887/1000000)⟩⟩, ⟨.polynomial 26, [116, 3, 111, 100, 32, 82, 70], ⟨257, true, (117869/1000000)⟩⟩, ⟨.polynomial 36, [10, 93, 81], ⟨138, true, (310001/1000000)⟩⟩, ⟨.polynomial 37, [9, 92, 79], ⟨139, true, (310001/1000000)⟩⟩]
def state21 : List Endpoint := [⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨257, true, (117869/1000000)⟩, ⟨46, true, (117887/1000000)⟩, ⟨256, true, (34327/250000)⟩, ⟨47, true, (68657/500000)⟩, ⟨789, true, (124001/1000000)⟩, ⟨129, true, (21869/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [95, 94, 8], ⟨389, true, (310001/1000000)⟩⟩, ⟨.polynomial 42, [82, 81, 7], ⟨189, true, (310001/1000000)⟩⟩, ⟨.polynomial 63, [23, 65], ⟨589, true, (80257/500000)⟩⟩, ⟨.polynomial 64, [19, 63], ⟨489, true, (80589/500000)⟩⟩, ⟨.polynomial 43, [31], ⟨123, true, (309249/1000000)⟩⟩, ⟨.polynomial 44, [36], ⟨13, true, (309251/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [82, 93, 49, 120, 9, 56, 23], ⟨467, true, (140453/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [82, 48, 117, 121, 45, 11, 32], ⟨267, true, (5687/40000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (5687/40000)⟩, ⟨467, true, (140453/1000000)⟩, ⟨13, true, (309251/1000000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (80589/500000)⟩, ⟨589, true, (80257/500000)⟩, ⟨189, true, (310001/1000000)⟩, ⟨389, true, (310001/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [82, 91, 119, 44, 124, 15, 76], ⟨269, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [83, 92, 120, 45, 118, 7], ⟨689, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [57, 89, 121, 55, 125, 54, 101], ⟨456, true, (108649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [84, 1, 40, 122, 132, 119, 37], ⟨236, true, (125257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [84, 112, 118, 0, 14, 34, 56], ⟨567, true, (35151/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [84, 106, 117, 45, 130, 22, 86], ⟨78, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [85, 107, 118, 46, 117, 13], ⟨789, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [85, 55, 120, 121, 50, 20, 43], ⟨67, true, (17787/125000)⟩⟩]
def state23 : List Endpoint := [⟨67, true, (17787/125000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨567, true, (35151/250000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (108649/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨67, true, (17787/125000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨567, true, (35151/250000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (108649/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (5687/40000)⟩, ⟨467, true, (140453/1000000)⟩, ⟨13, true, (309251/1000000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (80589/500000)⟩, ⟨589, true, (80257/500000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨156, true, (326211/1000000)⟩, ⟨148, true, (190431/500000)⟩, ⟨146, true, (325243/1000000)⟩, ⟨359, true, (7583/20000)⟩, ⟨357, true, (326211/1000000)⟩, ⟨347, true, (325243/1000000)⟩, ⟨278, true, (325969/1000000)⟩, ⟨239, true, (198509/500000)⟩, ⟨18, true, (397047/1000000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (192263/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 26, 27, 28, 29, 31, 32, 33, 37, 38, 39, 40, 42, 46, 50, 51, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 134, 135, 136, 137] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 49, 73, 8, 76, 5, 59], ⟨457, true, (27163/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [42, 2, 74, 27, 86, 29, 82], ⟨17, true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [42, 24, 20, 71, 25, 61, 58], ⟨569, true, (99591/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 61, 19, 28, 26, 62, 59], ⟨579, true, (123361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [43, 24, 22, 70, 72, 64, 25], ⟨468, true, (123543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 62, 21, 29, 73, 65, 26], ⟨478, true, (40027/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [35, 9, 71, 72, 94, 92, 36], ⟨26, true, (107099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [45, 4, 70, 73, 74, 21], ⟨136, true, (62001/500000)⟩⟩]
def state24 : List Endpoint := [⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩, ⟨478, true, (40027/200000)⟩, ⟨468, true, (123543/1000000)⟩, ⟨579, true, (123361/1000000)⟩, ⟨569, true, (99591/500000)⟩, ⟨17, true, (6263/50000)⟩, ⟨457, true, (27163/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [46, 5, 71, 74, 48, 69, 25], ⟨146, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [46, 59, 73, 74, 19, 7, 37], ⟨16, true, (217193/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 65, 19, 68, 97, 95, 3], ⟨27, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [47, 63, 5, 69, 82, 50, 30], ⟨357, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [48, 64, 6, 70, 82, 27], ⟨137, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [48, 62, 64, 68, 24, 17, 40], ⟨237, true, (5429/25000)⟩⟩, ⟨.polynomial 46, [97, 12, 71], ⟨15, true, (15563/50000)⟩⟩, ⟨.polynomial 47, [5, 95, 69], ⟨18, true, (403193/1000000)⟩⟩]
def state25 : List Endpoint := [⟨18, true, (403193/1000000)⟩, ⟨15, true, (15563/50000)⟩, ⟨237, true, (5429/25000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨16, true, (217193/1000000)⟩, ⟨146, false, (630243/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 58, [16, 95, 65], ⟨69, true, (41037/125000)⟩⟩, ⟨.polynomial 59, [17, 97, 67], ⟨78, true, (41037/125000)⟩⟩, ⟨.polynomial 48, [22, 93, 87], ⟨234, true, (311257/1000000)⟩⟩, ⟨.polynomial 49, [5, 92, 81], ⟨239, true, (10079/25000)⟩⟩, ⟨.polynomial 60, [28, 93, 69], ⟨269, true, (13127/40000)⟩⟩, ⟨.polynomial 61, [29, 95, 71], ⟨278, true, (13127/40000)⟩⟩, ⟨.polynomial 62, [91, 87, 31], ⟨347, true, (326453/1000000)⟩⟩, ⟨.polynomial 50, [89, 88, 26], ⟨357, true, (81651/250000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (81651/250000)⟩, ⟨347, true, (326453/1000000)⟩, ⟨278, true, (13127/40000)⟩, ⟨269, true, (13127/40000)⟩, ⟨239, true, (10079/25000)⟩, ⟨234, true, (311257/1000000)⟩, ⟨78, true, (41037/125000)⟩, ⟨69, true, (41037/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 2, [90, 87, 21], ⟨359, true, (192591/500000)⟩⟩, ⟨.polynomial 53, [83, 34, 80], ⟨146, true, (326453/1000000)⟩⟩, ⟨.polynomial 4, [84, 20, 78], ⟨148, true, (77227/200000)⟩⟩, ⟨.polynomial 54, [84, 30, 82], ⟨156, true, (81651/250000)⟩⟩, ⟨.polynomial 17, [112, 15, 27, 38, 111, 98, 67], ⟨47, true, (138009/1000000)⟩⟩, ⟨.polynomial 18, [105, 21, 34, 40, 104, 96, 69], ⟨256, true, (13801/100000)⟩⟩, ⟨.polynomial 25, [117, 36, 105, 108, 23, 42, 71], ⟨46, true, (29503/250000)⟩⟩, ⟨.polynomial 26, [117, 32, 114, 103, 20, 44, 76], ⟨257, true, (117931/1000000)⟩⟩]
def state27 : List Endpoint := [⟨257, true, (117931/1000000)⟩, ⟨46, true, (29503/250000)⟩, ⟨256, true, (13801/100000)⟩, ⟨47, true, (138009/1000000)⟩, ⟨156, true, (81651/250000)⟩, ⟨148, true, (77227/200000)⟩, ⟨146, true, (326453/1000000)⟩, ⟨359, true, (192591/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨257, true, (117931/1000000)⟩, ⟨46, true, (29503/250000)⟩, ⟨256, true, (13801/100000)⟩, ⟨47, true, (138009/1000000)⟩, ⟨156, true, (81651/250000)⟩, ⟨148, true, (77227/200000)⟩, ⟨146, true, (326453/1000000)⟩, ⟨359, true, (192591/500000)⟩, ⟨357, true, (81651/250000)⟩, ⟨347, true, (326453/1000000)⟩, ⟨278, true, (13127/40000)⟩, ⟨269, true, (13127/40000)⟩, ⟨239, true, (10079/25000)⟩, ⟨234, true, (311257/1000000)⟩, ⟨78, true, (41037/125000)⟩, ⟨69, true, (41037/125000)⟩, ⟨18, true, (403193/1000000)⟩, ⟨15, true, (15563/50000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩, ⟨468, true, (123543/1000000)⟩, ⟨579, true, (123361/1000000)⟩, ⟨17, true, (6263/50000)⟩, ⟨457, true, (27163/250000)⟩, ⟨67, true, (17787/125000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨456, true, (108649/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨137, false, (192263/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 27, 28, 30, 31, 32, 33, 34, 37, 38, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [13], ⟨123, true, (311257/1000000)⟩⟩, ⟨.polynomial 44, [18], ⟨13, true, (15563/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 58, 27, 80, 3, 32, 8], ⟨467, true, (140659/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 27, 77, 81, 25, 5, 14], ⟨267, true, (71303/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 53, 79, 31, 83, 30, 63], ⟨456, true, (2173/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 36, 20, 80, 88, 78, 17], ⟨236, true, (125909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 73, 77, 0, 6, 14, 32], ⟨567, true, (140671/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [49, 30, 77, 78, 27, 10, 21], ⟨67, true, (4457/31250)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (4457/31250)⟩, ⟨567, true, (140671/1000000)⟩, ⟨236, true, (125909/1000000)⟩, ⟨456, true, (2173/20000)⟩, ⟨267, true, (71303/500000)⟩, ⟨467, true, (140659/1000000)⟩, ⟨13, true, (15563/50000)⟩, ⟨123, true, (311257/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [48, 36, 77, 18, 88, 24, 84], ⟨17, true, (15739/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [48, 15, 30, 76, 16, 67, 64], ⟨569, true, (6307/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 67, 28, 19, 17, 68, 65], ⟨579, true, (124001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [49, 15, 32, 75, 77, 70, 16], ⟨468, true, (62051/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [50, 68, 30, 20, 78, 71, 17], ⟨478, true, (202229/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [32, 6, 76, 77, 96, 94, 33], ⟨26, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 1,7, false⟩, [33, 7, 77, 78, 49, 70], ⟨167, false, (6433/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [52, 64, 77, 78, 13, 6, 31], ⟨16, true, (219227/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (219227/1000000)⟩, ⟨167, false, (6433/25000)⟩, ⟨26, true, (1071/10000)⟩, ⟨478, true, (202229/1000000)⟩, ⟨468, true, (62051/500000)⟩, ⟨579, true, (124001/1000000)⟩, ⟨569, true, (6307/31250)⟩, ⟨17, true, (15739/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [52, 64, 66, 70, 15, 10, 28], ⟨237, true, (27399/125000)⟩⟩, ⟨.polynomial 46, [95, 8, 73], ⟨15, true, (38989/125000)⟩⟩, ⟨.polynomial 47, [2, 93, 71], ⟨18, true, (405227/1000000)⟩⟩, ⟨.polynomial 58, [11, 93, 67], ⟨69, true, (20539/62500)⟩⟩, ⟨.polynomial 59, [12, 95, 69], ⟨78, true, (20539/62500)⟩⟩, ⟨.polynomial 48, [15, 92, 88], ⟨234, true, (311909/1000000)⟩⟩, ⟨.polynomial 49, [5, 91, 82], ⟨239, true, (50649/125000)⟩⟩, ⟨.polynomial 60, [19, 92, 71], ⟨269, true, (164303/500000)⟩⟩]
def state30 : List Endpoint := [⟨269, true, (164303/500000)⟩, ⟨239, true, (50649/125000)⟩, ⟨234, true, (311909/1000000)⟩, ⟨78, true, (20539/62500)⟩, ⟨69, true, (20539/62500)⟩, ⟨18, true, (405227/1000000)⟩, ⟨15, true, (38989/125000)⟩, ⟨237, true, (27399/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [20, 94, 73], ⟨278, true, (164303/500000)⟩⟩, ⟨.polynomial 62, [92, 88, 22], ⟨347, true, (326659/1000000)⟩⟩, ⟨.polynomial 50, [90, 89, 19], ⟨357, true, (326671/1000000)⟩⟩, ⟨.polynomial 2, [91, 88, 17], ⟨359, true, (24239/62500)⟩⟩, ⟨.polynomial 53, [85, 25, 82], ⟨146, true, (326659/1000000)⟩⟩, ⟨.polynomial 4, [86, 16, 80], ⟨148, true, (388229/1000000)⟩⟩, ⟨.polynomial 54, [86, 23, 84], ⟨156, true, (326671/1000000)⟩⟩, ⟨.polynomial 17, [110, 49, 57, 29, 109, 99, 69], ⟨47, true, (69129/500000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (69129/500000)⟩, ⟨156, true, (326671/1000000)⟩, ⟨148, true, (388229/1000000)⟩, ⟨146, true, (326659/1000000)⟩, ⟨359, true, (24239/62500)⟩, ⟨357, true, (326671/1000000)⟩, ⟨347, true, (326659/1000000)⟩, ⟨278, true, (164303/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨47, true, (69129/500000)⟩, ⟨156, true, (326671/1000000)⟩, ⟨148, true, (388229/1000000)⟩, ⟨146, true, (326659/1000000)⟩, ⟨359, true, (24239/62500)⟩, ⟨357, true, (326671/1000000)⟩, ⟨347, true, (326659/1000000)⟩, ⟨278, true, (164303/500000)⟩, ⟨269, true, (164303/500000)⟩, ⟨239, true, (50649/125000)⟩, ⟨234, true, (311909/1000000)⟩, ⟨78, true, (20539/62500)⟩, ⟨69, true, (20539/62500)⟩, ⟨18, true, (405227/1000000)⟩, ⟨15, true, (38989/125000)⟩, ⟨167, false, (6433/25000)⟩, ⟨26, true, (1071/10000)⟩, ⟨468, true, (62051/500000)⟩, ⟨579, true, (124001/1000000)⟩, ⟨17, true, (15739/125000)⟩, ⟨456, true, (2173/20000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (27163/250000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 21, 23, 27, 31, 50, 52, 53, 58, 60, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 18, [67, 24, 20, 21, 66, 60, 34], ⟨256, true, (138259/1000000)⟩⟩, ⟨.polynomial 65, [77, 56, 74, 10, 24, 5, 43], ⟨257, true, (7401/62500)⟩⟩, ⟨.polynomial 66, [79, 50, 68, 15, 18, 4, 38], ⟨46, true, (118481/1000000)⟩⟩, ⟨.polynomial 43, [13], ⟨123, true, (311909/1000000)⟩⟩, ⟨.polynomial 44, [18], ⟨13, true, (38989/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 56, 24, 78, 2, 25, 8], ⟨467, true, (28151/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [46, 24, 75, 79, 22, 5, 14], ⟨267, true, (142703/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 34, 19, 77, 85, 75, 16], ⟨236, true, (31531/250000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (31531/250000)⟩, ⟨267, true, (142703/1000000)⟩, ⟨467, true, (28151/200000)⟩, ⟨13, true, (38989/125000)⟩, ⟨123, true, (311909/1000000)⟩, ⟨46, true, (118481/1000000)⟩, ⟨257, true, (7401/62500)⟩, ⟨256, true, (138259/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 70, 74, 0, 6, 13, 33], ⟨567, true, (140749/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [46, 26, 74, 75, 32, 9, 20], ⟨67, true, (28541/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [45, 36, 74, 17, 85, 23, 81], ⟨17, true, (7883/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 14, 35, 73, 15, 64, 61], ⟨569, true, (202877/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 64, 34, 18, 16, 65, 62], ⟨579, true, (62141/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [46, 14, 37, 72, 74, 67, 15], ⟨468, true, (4973/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 65, 36, 19, 75, 68, 16], ⟨478, true, (25379/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [47, 59, 72, 73, 10, 4, 28], ⟨16, true, (219897/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (219897/1000000)⟩, ⟨478, true, (25379/125000)⟩, ⟨468, true, (4973/40000)⟩, ⟨579, true, (62141/500000)⟩, ⟨569, true, (202877/1000000)⟩, ⟨17, true, (7883/62500)⟩, ⟨67, true, (28541/200000)⟩, ⟨567, true, (140749/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [47, 59, 61, 65, 12, 8, 25], ⟨237, true, (109931/500000)⟩⟩, ⟨.polynomial 46, [90, 6, 68], ⟨15, true, (4877/15625)⟩⟩, ⟨.polynomial 47, [2, 88, 66], ⟨18, true, (405897/1000000)⟩⟩, ⟨.polynomial 58, [9, 88, 62], ⟨69, true, (65741/200000)⟩⟩, ⟨.polynomial 59, [10, 90, 64], ⟨78, true, (65741/200000)⟩⟩, ⟨.polynomial 48, [13, 87, 83], ⟨234, true, (78031/250000)⟩⟩, ⟨.polynomial 49, [5, 86, 77], ⟨239, true, (202931/500000)⟩⟩, ⟨.polynomial 60, [16, 87, 66], ⟨269, true, (328703/1000000)⟩⟩]
def state34 : List Endpoint := [⟨269, true, (328703/1000000)⟩, ⟨239, true, (202931/500000)⟩, ⟨234, true, (78031/250000)⟩, ⟨78, true, (65741/200000)⟩, ⟨69, true, (65741/200000)⟩, ⟨18, true, (405897/1000000)⟩, ⟨15, true, (4877/15625)⟩, ⟨237, true, (109931/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 61, [17, 89, 68], ⟨278, true, (328703/1000000)⟩⟩, ⟨.polynomial 62, [87, 83, 19], ⟨347, true, (65351/200000)⟩⟩, ⟨.polynomial 50, [85, 84, 17], ⟨357, true, (326749/1000000)⟩⟩, ⟨.polynomial 2, [86, 83, 15], ⟨359, true, (388877/1000000)⟩⟩, ⟨.polynomial 53, [80, 22, 77], ⟨146, true, (65351/200000)⟩⟩, ⟨.polynomial 4, [81, 14, 75], ⟨148, true, (48629/125000)⟩⟩, ⟨.polynomial 54, [81, 21, 79], ⟨156, true, (326749/1000000)⟩⟩, ⟨.polynomial 17, [105, 53, 56, 26, 104, 94, 64], ⟨47, true, (138339/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (138339/1000000)⟩, ⟨156, true, (326749/1000000)⟩, ⟨148, true, (48629/125000)⟩, ⟨146, true, (65351/200000)⟩, ⟨359, true, (388877/1000000)⟩, ⟨357, true, (326749/1000000)⟩, ⟨347, true, (65351/200000)⟩, ⟨278, true, (328703/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨47, true, (138339/1000000)⟩, ⟨156, true, (326749/1000000)⟩, ⟨148, true, (48629/125000)⟩, ⟨146, true, (65351/200000)⟩, ⟨359, true, (388877/1000000)⟩, ⟨357, true, (326749/1000000)⟩, ⟨347, true, (65351/200000)⟩, ⟨278, true, (328703/1000000)⟩, ⟨269, true, (328703/1000000)⟩, ⟨239, true, (202931/500000)⟩, ⟨234, true, (78031/250000)⟩, ⟨78, true, (65741/200000)⟩, ⟨69, true, (65741/200000)⟩, ⟨18, true, (405897/1000000)⟩, ⟨15, true, (4877/15625)⟩, ⟨468, true, (4973/40000)⟩, ⟨579, true, (62141/500000)⟩, ⟨17, true, (7883/62500)⟩, ⟨123, true, (311909/1000000)⟩, ⟨167, false, (6433/25000)⟩, ⟨26, true, (1071/10000)⟩, ⟨456, true, (2173/20000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (27163/250000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (101551055071/126002000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 21, 28, 47, 48, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [67, 24, 21, 18, 66, 60, 34], ⟨256, true, (6917/50000)⟩⟩, ⟨.polynomial 65, [77, 56, 74, 10, 24, 5, 43], ⟨257, true, (118633/1000000)⟩⟩, ⟨.polynomial 66, [79, 50, 68, 15, 22, 4, 38], ⟨46, true, (23733/200000)⟩⟩, ⟨.polynomial 43, [13], ⟨123, true, (78031/250000)⟩⟩, ⟨.polynomial 44, [18], ⟨13, true, (4877/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [46, 56, 22, 78, 2, 26, 8], ⟨467, true, (70397/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [46, 22, 75, 79, 26, 5, 14], ⟨267, true, (17841/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 34, 19, 77, 85, 75, 16], ⟨236, true, (31549/250000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (31549/250000)⟩, ⟨267, true, (17841/125000)⟩, ⟨467, true, (70397/500000)⟩, ⟨13, true, (4877/15625)⟩, ⟨123, true, (78031/250000)⟩, ⟨46, true, (23733/200000)⟩, ⟨257, true, (118633/1000000)⟩, ⟨256, true, (6917/50000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [46, 70, 74, 0, 6, 13, 33], ⟨567, true, (14079/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [46, 24, 74, 75, 32, 9, 20], ⟨67, true, (17841/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [45, 36, 74, 17, 85, 23, 81], ⟨17, true, (126199/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 14, 35, 73, 15, 64, 61], ⟨569, true, (101651/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 64, 34, 18, 16, 65, 62], ⟨579, true, (124393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [46, 14, 37, 72, 74, 67, 15], ⟨468, true, (12441/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 65, 36, 19, 75, 68, 16], ⟨478, true, (101679/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [47, 59, 72, 73, 10, 4, 28], ⟨16, true, (110059/500000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (110059/500000)⟩, ⟨478, true, (101679/500000)⟩, ⟨468, true, (12441/100000)⟩, ⟨579, true, (124393/1000000)⟩, ⟨569, true, (101651/500000)⟩, ⟨17, true, (126199/1000000)⟩, ⟨67, true, (17841/125000)⟩, ⟨567, true, (14079/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [47, 59, 61, 65, 12, 8, 25], ⟨237, true, (220083/1000000)⟩⟩, ⟨.polynomial 46, [90, 6, 68], ⟨15, true, (312199/1000000)⟩⟩, ⟨.polynomial 47, [2, 88, 66], ⟨18, true, (203059/500000)⟩⟩, ⟨.polynomial 58, [9, 88, 62], ⟨69, true, (41091/125000)⟩⟩, ⟨.polynomial 59, [10, 90, 64], ⟨78, true, (41091/125000)⟩⟩, ⟨.polynomial 48, [13, 87, 83], ⟨234, true, (78049/250000)⟩⟩, ⟨.polynomial 49, [5, 86, 77], ⟨239, true, (406083/1000000)⟩⟩, ⟨.polynomial 60, [16, 87, 66], ⟨269, true, (41091/125000)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (41091/125000)⟩, ⟨239, true, (406083/1000000)⟩, ⟨234, true, (78049/250000)⟩, ⟨78, true, (41091/125000)⟩, ⟨69, true, (41091/125000)⟩, ⟨18, true, (203059/500000)⟩, ⟨15, true, (312199/1000000)⟩, ⟨237, true, (220083/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 61, [17, 89, 68], ⟨278, true, (41091/125000)⟩⟩, ⟨.polynomial 62, [87, 83, 19], ⟨347, true, (163397/500000)⟩⟩, ⟨.polynomial 50, [85, 84, 17], ⟨357, true, (32679/100000)⟩⟩, ⟨.polynomial 2, [86, 83, 15], ⟨359, true, (194651/500000)⟩⟩, ⟨.polynomial 4, [80, 13, 74], ⟨148, true, (194679/500000)⟩⟩, ⟨.polynomial 54, [80, 20, 78], ⟨156, true, (32679/100000)⟩⟩, ⟨.polynomial 17, [104, 52, 55, 25, 103, 93, 63], ⟨47, true, (27673/200000)⟩⟩, ⟨.polynomial 18, [98, 55, 52, 27, 97, 91, 65], ⟨256, true, (138367/1000000)⟩⟩]
def state39 : List Endpoint := [⟨256, true, (138367/1000000)⟩, ⟨47, true, (27673/200000)⟩, ⟨156, true, (32679/100000)⟩, ⟨148, true, (194679/500000)⟩, ⟨359, true, (194651/500000)⟩, ⟨357, true, (32679/100000)⟩, ⟨347, true, (163397/500000)⟩, ⟨278, true, (41091/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨256, true, (138367/1000000)⟩, ⟨47, true, (27673/200000)⟩, ⟨156, true, (32679/100000)⟩, ⟨148, true, (194679/500000)⟩, ⟨359, true, (194651/500000)⟩, ⟨357, true, (32679/100000)⟩, ⟨347, true, (163397/500000)⟩, ⟨278, true, (41091/125000)⟩, ⟨269, true, (41091/125000)⟩, ⟨239, true, (406083/1000000)⟩, ⟨234, true, (78049/250000)⟩, ⟨78, true, (41091/125000)⟩, ⟨69, true, (41091/125000)⟩, ⟨18, true, (203059/500000)⟩, ⟨15, true, (312199/1000000)⟩, ⟨468, true, (12441/100000)⟩, ⟨579, true, (124393/1000000)⟩, ⟨167, false, (6433/25000)⟩, ⟨26, true, (1071/10000)⟩, ⟨456, true, (2173/20000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (27163/250000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (11595970019/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [72, 51, 69, 9, 21, 4, 38], ⟨257, true, (23743/200000)⟩⟩, ⟨.polynomial 43, [11], ⟨123, true, (78049/250000)⟩⟩, ⟨.polynomial 44, [16], ⟨13, true, (312199/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [40, 19, 68, 72, 21, 3, 11], ⟨267, true, (28547/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [40, 29, 16, 70, 77, 68, 13], ⟨236, true, (126219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 63, 67, 0, 4, 10, 28], ⟨567, true, (17601/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 21, 67, 68, 27, 7, 17], ⟨67, true, (28547/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [40, 31, 67, 14, 78, 20, 74], ⟨17, true, (126223/1000000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (126223/1000000)⟩, ⟨67, true, (28547/200000)⟩, ⟨567, true, (17601/125000)⟩, ⟨236, true, (126219/1000000)⟩, ⟨267, true, (28547/200000)⟩, ⟨13, true, (312199/1000000)⟩, ⟨123, true, (78049/250000)⟩, ⟨257, true, (23743/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 56, 28, 14, 12, 57, 54], ⟨579, true, (62219/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [40, 11, 31, 64, 66, 59, 12], ⟨468, true, (31111/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 57, 30, 15, 67, 60, 13], ⟨478, true, (203493/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [41, 51, 64, 65, 8, 3, 24], ⟨16, true, (6881/31250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [41, 51, 53, 57, 10, 7, 21], ⟨237, true, (55039/250000)⟩⟩, ⟨.polynomial 46, [82, 5, 60], ⟨15, true, (312223/1000000)⟩⟩, ⟨.polynomial 47, [2, 80, 58], ⟨18, true, (25387/62500)⟩⟩, ⟨.polynomial 58, [8, 80, 54], ⟨69, true, (65747/200000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (65747/200000)⟩, ⟨18, true, (25387/62500)⟩, ⟨15, true, (312223/1000000)⟩, ⟨237, true, (55039/250000)⟩, ⟨16, true, (6881/31250)⟩, ⟨478, true, (203493/1000000)⟩, ⟨468, true, (31111/250000)⟩, ⟨579, true, (62219/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 59, [9, 82, 56], ⟨78, true, (65747/200000)⟩⟩, ⟨.polynomial 48, [12, 79, 75], ⟨234, true, (312219/1000000)⟩⟩, ⟨.polynomial 49, [5, 78, 69], ⟨239, true, (101539/250000)⟩⟩, ⟨.polynomial 60, [15, 79, 58], ⟨269, true, (65747/200000)⟩⟩, ⟨.polynomial 61, [16, 81, 60], ⟨278, true, (65747/200000)⟩⟩, ⟨.polynomial 4, [69, 10, 63], ⟨148, true, (389493/1000000)⟩⟩, ⟨.polynomial 54, [69, 16, 67], ⟨156, true, (40851/125000)⟩⟩, ⟨.polynomial 17, [93, 43, 46, 20, 92, 82, 54], ⟨47, true, (69187/500000)⟩⟩]
def state42 : List Endpoint := [⟨47, true, (69187/500000)⟩, ⟨156, true, (40851/125000)⟩, ⟨148, true, (389493/1000000)⟩, ⟨278, true, (65747/200000)⟩, ⟨269, true, (65747/200000)⟩, ⟨239, true, (101539/250000)⟩, ⟨234, true, (312219/1000000)⟩, ⟨78, true, (65747/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [87, 46, 43, 22, 86, 80, 56], ⟨256, true, (17297/125000)⟩⟩, ⟨.polynomial 43, [7], ⟨123, true, (312219/1000000)⟩⟩, ⟨.polynomial 44, [12], ⟨13, true, (312223/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 18, 92, 96, 45, 2, 7], ⟨267, true, (71369/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 53, 12, 94, 101, 92, 9], ⟨236, true, (126227/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [63, 19, 90, 91, 50, 5, 12], ⟨67, true, (142737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 54, 90, 9, 101, 15, 97], ⟨17, true, (126231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [62, 8, 53, 86, 88, 81, 9], ⟨468, true, (124459/1000000)⟩⟩]
def state43 : List Endpoint := [⟨468, true, (124459/1000000)⟩, ⟨17, true, (126231/1000000)⟩, ⟨67, true, (142737/1000000)⟩, ⟨236, true, (126227/1000000)⟩, ⟨267, true, (71369/500000)⟩, ⟨13, true, (312223/1000000)⟩, ⟨123, true, (312219/1000000)⟩, ⟨256, true, (17297/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨468, true, (124459/1000000)⟩, ⟨17, true, (126231/1000000)⟩, ⟨67, true, (142737/1000000)⟩, ⟨236, true, (126227/1000000)⟩, ⟨267, true, (71369/500000)⟩, ⟨13, true, (312223/1000000)⟩, ⟨123, true, (312219/1000000)⟩, ⟨239, true, (101539/250000)⟩, ⟨18, true, (25387/62500)⟩, ⟨167, false, (6433/25000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (27163/250000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 13, 17, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [20, 26, 38, 39, 5, 1, 8], ⟨16, true, (27527/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [20, 26, 28, 32, 7, 4, 8], ⟨237, true, (11009/50000)⟩⟩, ⟨.polynomial 46, [53, 3, 34], ⟨15, true, (312231/1000000)⟩⟩, ⟨.polynomial 47, [2, 51, 33], ⟨18, true, (50777/125000)⟩⟩, ⟨.polynomial 58, [6, 51, 29], ⟨69, true, (328737/1000000)⟩⟩, ⟨.polynomial 59, [7, 53, 31], ⟨78, true, (328737/1000000)⟩⟩, ⟨.polynomial 48, [9, 51, 47], ⟨234, true, (312227/1000000)⟩⟩, ⟨.polynomial 49, [5, 50, 43], ⟨239, true, (20309/50000)⟩⟩]
def state44 : List Endpoint := [⟨239, true, (20309/50000)⟩, ⟨234, true, (312227/1000000)⟩, ⟨78, true, (328737/1000000)⟩, ⟨69, true, (328737/1000000)⟩, ⟨18, true, (50777/125000)⟩, ⟨15, true, (312231/1000000)⟩, ⟨237, true, (11009/50000)⟩, ⟨16, true, (27527/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 61, [12, 52, 34], ⟨278, true, (164369/500000)⟩⟩, ⟨.polynomial 17, [61, 19, 22, 14, 60, 51, 30], ⟨47, true, (138377/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨123, true, (312227/1000000)⟩⟩, ⟨.polynomial 44, [8], ⟨13, true, (312231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [36, 27, 7, 60, 66, 58, 4], ⟨236, true, (126229/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 13, 57, 58, 24, 3, 7], ⟨67, true, (71369/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [36, 28, 57, 5, 67, 10, 63], ⟨17, true, (126233/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [35, 41, 53, 54, 3, 0, 11], ⟨16, true, (3441/15625)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (3441/15625)⟩, ⟨17, true, (126233/1000000)⟩, ⟨67, true, (71369/500000)⟩, ⟨236, true, (126229/1000000)⟩, ⟨13, true, (312231/1000000)⟩, ⟨123, true, (312227/1000000)⟩, ⟨47, true, (138377/1000000)⟩, ⟨278, true, (164369/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [35, 41, 43, 47, 5, 3, 8], ⟨237, true, (55047/250000)⟩⟩, ⟨.polynomial 46, [68, 2, 49], ⟨15, true, (312233/1000000)⟩⟩, ⟨.polynomial 47, [2, 66, 48], ⟨18, true, (25389/62500)⟩⟩, ⟨.polynomial 58, [5, 66, 44], ⟨69, true, (164369/500000)⟩⟩, ⟨.polynomial 48, [7, 65, 61], ⟨234, true, (312229/1000000)⟩⟩, ⟨.polynomial 49, [4, 64, 57], ⟨239, true, (101547/250000)⟩⟩, ⟨.polynomial 43, [1], ⟨123, true, (312229/1000000)⟩⟩, ⟨.polynomial 44, [5], ⟨13, true, (312233/1000000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (312233/1000000)⟩, ⟨123, true, (312229/1000000)⟩, ⟨239, true, (101547/250000)⟩, ⟨234, true, (312229/1000000)⟩, ⟨69, true, (164369/500000)⟩, ⟨18, true, (25389/62500)⟩, ⟨15, true, (312233/1000000)⟩, ⟨237, true, (55047/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨13, true, (312233/1000000)⟩, ⟨123, true, (312229/1000000)⟩, ⟨239, true, (101547/250000)⟩, ⟨69, true, (164369/500000)⟩, ⟨18, true, (25389/62500)⟩, ⟨278, true, (164369/500000)⟩, ⟨167, false, (6433/25000)⟩, ⟨137, true, (62001/500000)⟩, ⟨136, true, (62001/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨156, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (11572763717379/25100000000000)⟩, ⟨289, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (54728882402113/100400000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 4, 5, 15, 33, 34, 36, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 67, 69, 70, 72, 73, 74, 75, 77, 78] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [17, 10, 3, 36, 41, 35, 2], ⟨236, true, (12623/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [17, 10, 34, 6, 41, 5, 38], ⟨17, true, (63117/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [17, 21, 32, 33, 2, 0, 6], ⟨16, true, (110113/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [17, 21, 23, 27, 4, 2, 5], ⟨237, true, (22019/100000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (22019/100000)⟩, ⟨16, true, (110113/500000)⟩, ⟨17, true, (63117/500000)⟩, ⟨236, true, (12623/100000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4]),(-1,[3])]
def factor6 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-54728882402113/100400000000000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-110113/500000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-22019/100000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((1297/2000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-62001/500000),[])]
def factor16 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-62001/500000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor22 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor23 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6]), ((1297/2000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((6433/25000),[])]
def factor28 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor30 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
namespace CoordinateRelation34
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,8,4)]), (1,[(0,4,1)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation34
def factor34 : Polynomial := [(-1,[11]), (1,[3, 10]), (-1,[0, 10]), (1,[5]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8]), ((-2697/5000),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (2,3,8,5) [6] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[2, 11]), (-1,[4, 11]), (1,[10]), (-1,[1]), ((-449/1000),[])]
namespace CoordinateRelation36
def terms : SignedPoly := [((-2697/5000),[]), (1,[(2,3,5)]), (1,[(2,5,9)]), (-1,[(2,6,7)]), (1,[(5,6,7)])]
end CoordinateRelation36
def factor36 : Polynomial := [(1,[2]), (1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1, 9]), (-1,[1, 7]), (-1,[6]), (-1,[4, 9]), (1,[4, 7]), (1,[8]), ((-2697/5000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (3,8,9,1) [6, 7] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-93/125),[])]
namespace CoordinateRelation38
def terms : SignedPoly := [((-2697/5000),[]), (1,[(3,8,9)]), (1,[(3,9,1)]), (-1,[(3,6,7)]), (1,[(9,6,7)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), (1,[5, 12]), (-1,[2, 5]), (1,[2, 9]), (-1,[2, 7]), (1,[8, 13]), (-1,[6, 13]), (-1,[9, 12]), (1,[7, 12]), ((-2697/5000),[])]
namespace CoordinateRelation39
def terms : SignedPoly := [((-2697/5000),[]), (1,[(3,8,9)]), (1,[(3,9,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation39
def factor39 : Polynomial := [(1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), (1,[5, 12]), (-1,[2, 5]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), (1,[5, 6]), (-1,[5, 8]), ((-2697/5000),[])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (1,6,8,9) [7] true
end CoordinateRelation41
def factor41 : Polynomial := [(-1,[5, 6]), (1,[5, 12]), (1,[10, 13]), (-1,[7, 10]), (-1,[11, 12]), (1,[6, 11]), ((-449/1000),[])]
namespace CoordinateRelation42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation42
def factor42 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
namespace CoordinateRelation43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation43
def factor43 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
end CoordinateRelation44
def factor44 : Polynomial := [(1,[2, 5]), (-1,[2, 3]), (-1,[4, 5]), (1,[3, 4])]
def factor45 : Polynomial := [((-5020000/1319477),[0]), ((1939477/1319477),[])]
def factor46 : Polynomial := [((251000000/65936451),[1]), ((-31000000/65936451),[])]
def factor47 : Polynomial := [((50200000/17091043),[3]), ((-26908957/17091043),[])]
def factor48 : Polynomial := [((200000/60083),[7]), ((-43301/60083),[])]
def factor49 : Polynomial := [((200000/36499),[10]), ((-163501/36499),[])]
def factor50 : Polynomial := [((-502000000/91259841),[11]), ((153259841/91259841),[])]
def factor51 : Polynomial := [((-251000000/45729191),[12]), ((76729191/45729191),[])]
def factor52 : Polynomial := [((-200000/36499),[13]), ((200000/36499),[])]
def factor53 : Polynomial := [((5020000/1319477),[0]), ((-620000/1319477),[])]
def factor54 : Polynomial := [((-50200000/17091043),[5]), ((44000000/17091043),[])]
def factor55 : Polynomial := [((-50200000/17091043),[2]), ((44000000/17091043),[])]
def factor56 : Polynomial := [((-62500/20631),[6]), ((11355/4784),[])]
def factor57 : Polynomial := [((-251000000/65936451),[1]), ((96936451/65936451),[])]
def factor58 : Polynomial := [((50200000/17091043),[4]), ((-26908957/17091043),[])]
def factor59 : Polynomial := [((62500/20631),[6]), ((-6571/4784),[])]
def factor60 : Polynomial := [((-200000/36499),[10]), ((200000/36499),[])]
def factor61 : Polynomial := [((50200000/17091043),[5]), ((-26908957/17091043),[])]
def factor62 : Polynomial := [((500000/150189),[8]), ((-216505/300378),[])]
def factor63 : Polynomial := [((6250/2063),[9]), ((-90683/66016),[])]
def factor64 : Polynomial := [((-50200000/17091043),[3]), ((44000000/17091043),[])]
def factor65 : Polynomial := [((-50200000/17091043),[4]), ((44000000/17091043),[])]
def factor66 : Polynomial := [((502000000/91259841),[11]), ((-62000000/91259841),[])]
def factor67 : Polynomial := [((251000000/45729191),[12]), ((-31000000/45729191),[])]
def factor68 : Polynomial := [((200000/36499),[13]), ((-163501/36499),[])]
def factor69 : Polynomial := [((-6250/2063),[9]), ((156699/66016),[])]
def factor70 : Polynomial := [((50200000/17091043),[2]), ((-26908957/17091043),[])]
def factor71 : Polynomial := [((-500000/150189),[8]), ((516883/300378),[])]
def factor72 : Polynomial := [((-200000/60083),[7]), ((103384/60083),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61, factor62, factor63, factor64, factor65, factor66, factor67, factor68, factor69, factor70, factor71, factor72]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40, .physical 41, .physical 42, .physical 43, .physical 44, .physical 45, .physical 46, .physical 47, .physical 48, .physical 49, .physical 50, .physical 51, .physical 52, .physical 53, .physical 54, .physical 55, .physical 56, .physical 57, .physical 58, .physical 59, .physical 60, .physical 61, .physical 62, .physical 63, .physical 64, .physical 65, .physical 66, .physical 67, .physical 68, .physical 69, .physical 70, .physical 71, .physical 72], [(34,[0, 45]), (2,[0, 46]), (15,[0, 47]), (9,[0, 48]), (34,[0, 49]), (1,[0, 50]), (46,[0, 51]), (22,[0, 52]), (32,[1, 51]), (111,[2, 53]), (26,[2, 54]), (7,[2, 48]), (2,[2, 51]), (110,[3, 55]), (1,[3, 56]), (34,[4, 53]), (2,[4, 57]), (60,[4, 55]), (30,[4, 58]), (1,[4, 59]), (35,[4, 60]), (44,[4, 50]), (27,[4, 51]), (7,[5, 46]), (28,[5, 55]), (33,[5, 61]), (25,[5, 56]), (29,[5, 62]), (38,[5, 63]), (13,[5, 50]), (92,[6, 50]), (46,[6, 51]), (34,[7, 52]), (7,[8, 52]), (34,[9]), (17,[9, 53]), (33,[9, 55]), (18,[9, 64]), (214,[9, 65]), (35,[9, 66]), (167,[9, 67]), (41,[9, 68]), (22,[10, 60]), (32,[11, 50]), (81,[11, 51]), (21,[12, 46]), (193,[12, 64]), (71,[12, 65]), (26,[12, 54]), (115,[12, 66]), (15,[12, 67]), (8,[13, 60]), (600,[14]), (17,[14, 45]), (67,[14, 47]), (22,[14, 61]), (34,[14, 49]), (55,[14, 66]), (14,[14, 51]), (151,[14, 68]), (113,[15, 52]), (146,[16, 60]), (88,[17, 50]), (1,[17, 52]), (41,[18, 64]), (72,[18, 62]), (135,[18, 69]), (11,[18, 66]), (14,[18, 67]), (749,[19]), (87,[19, 45]), (275,[19, 61]), (298,[19, 63]), (71,[19, 49]), (350,[20, 48]), (2,[21, 51]), (1,[22, 54]), (52,[22, 48]), (63,[23, 62]), (641,[24]), (79,[24, 57]), (73,[24, 70]), (111,[24, 58]), (1,[24, 61]), (121,[24, 49]), (1,[24, 50]), (66,[24, 67]), (18,[24, 68]), (34,[25, 52]), (61,[26, 51]), (67,[27, 52]), (6,[28, 58]), (402,[28, 62]), (10,[29, 60]), (678,[30]), (108,[30, 57]), (294,[30, 70]), (1,[30, 64]), (1,[30, 61]), (363,[30, 59]), (24,[30, 51]), (19,[30, 68]), (43,[31, 65]), (79,[31, 56]), (123,[31, 48]), (5,[31, 67]), (1000,[32]), (81,[32, 70]), (26,[32, 58]), (46,[32, 66]), (81,[32, 51]), (231,[32, 68]), (826,[33]), (26,[33, 65]), (139,[33, 61]), (201,[33, 49]), (134,[33, 50]), (20,[33, 67]), (1,[34, 46]), (104,[34, 51]), (6,[35, 52]), (92,[36, 50]), (21,[37, 64]), (44,[37, 65]), (32,[37, 56]), (242,[37, 48]), (259,[37, 62]), (25,[37, 69]), (26,[38, 64]), (28,[39, 65]), (79,[40, 56]), (44,[40, 48]), (135,[41, 69]), (246,[42]), (34,[42, 53]), (112,[42, 46]), (110,[42, 58]), (1,[42, 59]), (100,[42, 62]), (25,[42, 69]), (8,[42, 49]), (1,[42, 50]), (27,[42, 51]), (494,[43]), (95,[43, 53]), (48,[43, 46]), (26,[43, 47]), (32,[43, 56]), (20,[43, 48]), (3,[43, 49]), (14,[43, 50]), (46,[43, 51]), (34,[43, 68]), (43,[44, 45]), (110,[44, 57]), (1,[44, 56]), (35,[44, 71]), (3,[53, 45, 55]), (9,[53, 53, 65]), (1,[53, 53, 56]), (1,[53, 45, 60]), (2,[53, 46, 64]), (2,[53, 46, 65]), (3,[53, 46, 50]), (5,[53, 46, 51]), (2,[45, 57, 52]), (10,[53, 70, 54]), (4,[45, 55, 60]), (1,[53, 70, 50]), (15,[53, 64, 65]), (2,[53, 64, 56]), (1,[45, 64, 60]), (6,[53, 65, 54]), (21,[53, 65, 56]), (11,[45, 65, 60]), (14,[53, 65, 66]), (2,[53, 59, 50]), (5,[53, 59, 51]), (1,[45, 59, 52]), (1,[45, 72, 60]), (5,[53, 48, 51]), (7,[53, 71, 50]), (5,[53, 62, 51]), (2,[45, 60, 66]), (3,[45, 60, 67]), (10,[46, 46, 64]), (9,[46, 57, 54]), (2,[46, 46, 69]), (1,[46, 57, 52]), (3,[46, 64, 65]), (1,[46, 64, 62]), (19,[46, 64, 69]), (1,[46, 47, 60]), (3,[46, 47, 50]), (5,[46, 64, 67]), (1,[46, 64, 68]), (8,[57, 64, 52]), (6,[46, 65, 69]), (3,[57, 65, 52]), (2,[46, 61, 60]), (4,[46, 54, 50]), (1,[57, 54, 52]), (5,[46, 48, 50]), (6,[46, 72, 51]), (6,[46, 62, 50]), (1,[57, 71, 52]), (5,[57, 63, 60]), (2,[46, 63, 50]), (1,[57, 66, 52]), (1,[57, 67, 52]), (8,[55, 64, 54]), (5,[70, 64, 50]), (21,[55, 65, 54]), (4,[70, 65, 50]), (2,[70, 54, 50]), (8,[55, 61, 51]), (2,[55, 48, 60]), (2,[70, 48, 50]), (5,[55, 48, 52]), (3,[70, 63, 60]), (18,[55, 63, 52]), (4,[55, 60, 68]), (1,[55, 50, 50]), (1,[70, 50, 51]), (3,[64, 54, 67]), (2,[64, 56, 51]), (2,[47, 59, 52]), (1,[47, 72, 51]), (11,[47, 62, 60]), (1,[64, 71, 60]), (10,[64, 62, 52]), (13,[64, 69, 51]), (6,[47, 60, 51]), (2,[64, 49, 52]), (2,[64, 50, 51]), (2,[65, 54, 67]), (17,[65, 56, 50]), (2,[65, 59, 52]), (12,[65, 48, 60]), (12,[58, 48, 52]), (3,[58, 71, 50]), (1,[65, 62, 52]), (3,[58, 63, 60]), (1,[65, 49, 52]), (1,[65, 60, 68]), (2,[65, 50, 51]), (3,[58, 50, 52]), (21,[54, 59, 60]), (2,[54, 62, 60]), (2,[54, 62, 52]), (1,[54, 60, 51]), (1,[54, 60, 68]), (12,[59, 49, 52]), (12,[59, 50, 51]), (3,[56, 50, 52]), (1,[59, 67, 52]), (1,[48, 60, 52]), (2,[48, 50, 51]), (1,[48, 51, 51]), (2,[62, 60, 52]), (3,[62, 50, 50]), (3,[62, 50, 51]), (3,[63, 60, 66]), (6,[69, 60, 51]), (10,[63, 60, 68]), (10,[63, 50, 51]), (1,[49, 50, 51]), (1,[60, 66, 67]), (1,[66, 67, 52]), (1,[50, 51, 68])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage0.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage0.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t2
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (54728882402113/100400000000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((54728882402113/100400000000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (110113/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((110113/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (22019/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((22019/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (1297/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((1297/2000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (62001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((62001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (62001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((62001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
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
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, false, (1297/2000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,6)) ≤ (((1297/2000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, false, (6433/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (1,6,7)) ≤ (((6433/25000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation34.terms (by
      have hSpread := p.quad_spread (i := 7) (j := 0) (k := 3) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 1) (b := 0)
          (c := 8) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 0) (c := 8) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 0) (c := 8) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (1,8,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (1,8,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation34.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation36.terms (by
      have hSpread := p.quad_spread (i := 6) (j := 1) (k := 2) (l := 5) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 9) (b := 2)
          (c := 3) (d := 5) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 9) (b := 2) (c := 3) (d := 5) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 9) (b := 2) (c := 3) (d := 5) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (2,5,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (2,5,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (9,3,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (9,3,7)) (sg := false) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 5) (W 6) (W 7)-sarea (W 2) (W 6) (W 7))
      norm_num [CoordinateRelation36.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation38.terms (by
      have hSpread := p.quad_spread (i := 7) (j := 2) (k := 3) (l := 6) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 1) (b := 3)
          (c := 8) (d := 9) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 3) (c := 8) (d := 9) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 3) (c := 8) (d := 9) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (3,9,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (3,9,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (1,8,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (1,8,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 9) (W 6) (W 7)-sarea (W 3) (W 6) (W 7))
      norm_num [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation39.terms (by
      have hSpread := p.quad_spread (i := 2) (j := 3) (k := 6) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 3) (b := 8)
          (c := 9) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 3) (b := 8) (c := 9) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 3) (b := 8) (c := 9) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (8,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (8,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (3,9,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (3,9,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 8) (W 6) (W 7))
      norm_num [CoordinateRelation39.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] true (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation42.terms (by simpa [CoordinateRelation42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation43.terms (by simpa [CoordinateRelation43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation44.terms (by
      have h := p.upper_area.1
      norm_num [CoordinateRelation44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation44.terms) hs (by decide +kernel) hr
    unfold factor44
    norm_num [CoordinateRelation44.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (7727/20000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (31/251) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (107207/200000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (43301/200000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (163501/200000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).2
    have h' : coords a h b c e f X 11 ≤ (153259841/502000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (76729191/251000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (31/251) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (156699/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (386201/1000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor57
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (107207/200000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor58
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (453399/1000000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor59
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor60
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (107207/200000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor61
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (43301/200000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor62
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (90683/200000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor63
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor64
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (220/251) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor65
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (31/251) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor66
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (31/251) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor67
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (163501/200000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor68
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (156699/200000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor69
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (107207/200000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor70
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (516883/1000000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor71
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (12923/25000) := by
      norm_num [Box.upper,Stage0.terminalBox] at hbnd
      exact hbnd
    unfold factor72
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact weighted_false p hbox hs hstate47


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(76729191/251000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(153259841/502000000),true⟩)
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
  have hbox := BoundsRppmpmmpmppl.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmppll
