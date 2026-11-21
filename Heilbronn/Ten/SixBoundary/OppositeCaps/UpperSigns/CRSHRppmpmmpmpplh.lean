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

/-! The scalar contradiction of the CR/SH route Rppmpmmpmpplh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpplh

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

def splitBox : Box := [((31/251),(7727/20000)), ((31/251),(470307/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((451999/1000000),(156699/200000)), ((43301/200000),(3399/6250)), ((43301/200000),(65673/125000)), ((452191/1000000),(156699/200000)), ((163501/200000),1), ((153259841/502000000),(487091/1000000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-897637161/1000000000000))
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
  have hf7 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-435021657833/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-29635304963261/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-10651/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-271575104997/5020000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((261375855681/3137500000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1092238571787/25100000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-66402656109/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,7,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨378, false, (103830888981/200000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨138, false, (33521570774087/50200000000000)⟩, ⟨348, false, (26607479574087/100400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (18914148542904163/25200400000000000)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨78, false, (62311255624859/100400000000000)⟩, ⟨19, false, (14501817099/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (14827069251473/125500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (165506536566047/502000000000000)⟩, ⟨249, true, (5233500718741/10040000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (626636527/1575025000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨38, true, (19920755774087/100400000000000)⟩, ⟨28, true, (15551067881/126002000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (67348039329919239/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((67348039329919239/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (286740159/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((286740159/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (103830888981/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((103830888981/200000000000))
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
    cap_seed hs (3,1,8) false (33521570774087/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((33521570774087/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (26607479574087/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((26607479574087/100400000000000))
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
    cap_seed hs (2,5,8) false (18914148542904163/25200400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((18914148542904163/25200400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (3154141749/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((3154141749/6300100000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (107610944929/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((107610944929/126002000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (62311255624859/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((62311255624859/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (14501817099/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((14501817099/63001000000))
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
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (286740159/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((286740159/502000000))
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
    cap_seed hs (0,3,9) true (50778604921/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((50778604921/63001000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,8,9) false (14827069251473/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-14827069251473/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (165506536566047/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-165506536566047/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (5233500718741/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-5233500718741/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (626636527/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-626636527/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (231896213/1260020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-231896213/1260020000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (19920755774087/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-19920755774087/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (15551067881/126002000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-15551067881/126002000000))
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 5 2 4 6 8
def clause : Clause := [[(-1,[246, 58]), (-1,[468, 25]), (-1,[268, 45]), (1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (-1,[346, 28]), (-1,[246, 38]), (1,[236, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (-1,[146, 28]), (1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 0 3 6 8
def clause : Clause := [[(1,[36, 248]), (-1,[368, 24]), (-1,[68, 234]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (1,[569, 234]), (-1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (-1,[135, 246]), (1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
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
def rel : Relation := Relation.supportPent (0,7,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,4,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.2
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [58, 50, 55, 53, 6], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 1, [58, 42, 56, 43, 2], ⟨345, true, (133103/1000000)⟩⟩, ⟨.polynomial 2, [69, 30, 65, 40, 3], ⟨127, true, (70477/500000)⟩⟩, ⟨.polynomial 3, [60, 31, 53, 41, 4], ⟨137, true, (7921/50000)⟩⟩, ⟨.polynomial 4, [79, 30, 76, 34, 20], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [70, 37, 64, 46, 13], ⟨489, true, (12991/100000)⟩⟩, ⟨.polynomial 6, [84, 0, 78, 46, 25], ⟨589, true, (24417/200000)⟩⟩, ⟨.polynomial 7, [71, 51, 67, 61, 17], ⟨479, true, (1433/12500)⟩⟩]
def state0 : List Endpoint := [⟨479, true, (1433/12500)⟩, ⟨589, true, (24417/200000)⟩, ⟨489, true, (12991/100000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨137, true, (7921/50000)⟩, ⟨127, true, (70477/500000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨358, true, (2259/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 51, 67, 52, 18], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [75, 88, 45, 97, 71, 91, 18], ⟨56, true, (140499/1000000)⟩⟩, ⟨.polynomial 10, [81, 85, 66, 94, 76, 93, 30], ⟨236, true, (3913/40000)⟩⟩, ⟨.polynomial 11, [78, 86, 50, 95, 77, 88, 31], ⟨126, true, (38597/200000)⟩⟩, ⟨.polynomial 12, [41, 95, 58, 89, 61, 87, 25], ⟨136, true, (125581/1000000)⟩⟩, ⟨.polynomial 13, [60, 102, 88, 84, 96, 79, 22], ⟨36, true, (12109/100000)⟩⟩, ⟨.polynomial 14, [44, 103, 89, 81, 91, 80, 23], ⟨16, true, (91903/500000)⟩⟩, ⟨.polynomial 15, [67, 79, 61, 83, 66, 81, 27], ⟨569, true, (68619/500000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (68619/500000)⟩, ⟨16, true, (91903/500000)⟩, ⟨36, true, (12109/100000)⟩, ⟨136, true, (125581/1000000)⟩, ⟨126, true, (38597/200000)⟩, ⟨236, true, (3913/40000)⟩, ⟨56, true, (140499/1000000)⟩, ⟨789, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [14, 4, 58, 5, 69, 82, 22], ⟨256, true, (116727/1000000)⟩⟩, ⟨.polynomial 17, [56, 61, 48, 71, 55, 63, 20], ⟨467, true, (31743/250000)⟩⟩, ⟨.polynomial 18, [56, 61, 46, 72, 55, 62, 21], ⟨478, true, (157291/1000000)⟩⟩, ⟨.polynomial 19, [54, 63, 50, 70, 53, 65, 22], ⟨567, true, (53059/500000)⟩⟩, ⟨.polynomial 20, [44, 97, 93, 50, 94, 48, 20], ⟨67, true, (11327/100000)⟩⟩, ⟨.polynomial 21, [65, 84, 81, 71, 90, 49, 21], ⟨237, true, (154453/1000000)⟩⟩, ⟨.polynomial 22, [46, 85, 82, 52, 83, 50, 22], ⟨267, true, (12209/100000)⟩⟩, ⟨.polynomial 23, [112, 18, 89, 95, 109, 17, 30], ⟨46, true, (111339/1000000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (111339/1000000)⟩, ⟨267, true, (12209/100000)⟩, ⟨237, true, (154453/1000000)⟩, ⟨67, true, (11327/100000)⟩, ⟨567, true, (53059/500000)⟩, ⟨478, true, (157291/1000000)⟩, ⟨467, true, (31743/250000)⟩, ⟨256, true, (116727/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [112, 15, 104, 83, 109, 17, 37], ⟨257, true, (56707/500000)⟩⟩, ⟨.polynomial 25, [1, 100, 61], ⟨48, true, (297339/1000000)⟩⟩, ⟨.polynomial 26, [11, 101, 56], ⟨18, true, (184903/500000)⟩⟩, ⟨.polynomial 27, [6, 102, 52], ⟨78, true, (29927/100000)⟩⟩, ⟨.polynomial 28, [7, 101, 52], ⟨69, true, (29927/100000)⟩⟩, ⟨.polynomial 29, [18, 95, 85], ⟨234, true, (11353/40000)⟩⟩, ⟨.polynomial 30, [8, 90, 74], ⟨239, true, (340453/1000000)⟩⟩, ⟨.polynomial 31, [8, 93, 56], ⟨278, true, (30809/100000)⟩⟩]
def state3 : List Endpoint := [⟨278, true, (30809/100000)⟩, ⟨239, true, (340453/1000000)⟩, ⟨234, true, (11353/40000)⟩, ⟨69, true, (29927/100000)⟩, ⟨78, true, (29927/100000)⟩, ⟨18, true, (184903/500000)⟩, ⟨48, true, (297339/1000000)⟩, ⟨257, true, (56707/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [9, 92, 56], ⟨269, true, (30809/100000)⟩⟩, ⟨.polynomial 33, [39, 29, 71], ⟨347, false, (25003/40000)⟩⟩, ⟨.polynomial 34, [90, 82, 16], ⟨347, true, (78243/250000)⟩⟩, ⟨.polynomial 35, [87, 83, 15], ⟨357, true, (146059/500000)⟩⟩, ⟨.polynomial 36, [88, 82, 20], ⟨359, true, (161619/500000)⟩⟩, ⟨.polynomial 37, [24, 84, 67], ⟨138, true, (311581/1000000)⟩⟩, ⟨.polynomial 38, [85, 84, 33], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 39, [77, 21, 70], ⟨146, true, (78243/250000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨138, true, (311581/1000000)⟩, ⟨359, true, (161619/500000)⟩, ⟨357, true, (146059/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨347, false, (25003/40000)⟩, ⟨269, true, (30809/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [78, 21, 68], ⟨148, true, (343291/1000000)⟩⟩, ⟨.polynomial 41, [75, 21, 72], ⟨156, true, (146059/500000)⟩⟩, ⟨.polynomial 42, [70, 69, 33], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 43, [15, 63], ⟨47, true, (132171/1000000)⟩⟩, ⟨.polynomial 44, [3, 44], ⟨489, true, (163927/1000000)⟩⟩, ⟨.polynomial 45, [15], ⟨123, true, (11353/40000)⟩⟩, ⟨.polynomial 46, [127], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 47, [45], ⟨135, false, (866897/1000000)⟩⟩]
def state5 : List Endpoint := [⟨135, false, (866897/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (11353/40000)⟩, ⟨489, true, (163927/1000000)⟩, ⟨47, true, (132171/1000000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (146059/500000)⟩, ⟨148, true, (343291/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨135, false, (866897/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (11353/40000)⟩, ⟨489, true, (163927/1000000)⟩, ⟨47, true, (132171/1000000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (146059/500000)⟩, ⟨148, true, (343291/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨138, true, (311581/1000000)⟩, ⟨359, true, (161619/500000)⟩, ⟨357, true, (146059/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨347, false, (25003/40000)⟩, ⟨269, true, (30809/100000)⟩, ⟨278, true, (30809/100000)⟩, ⟨239, true, (340453/1000000)⟩, ⟨234, true, (11353/40000)⟩, ⟨69, true, (29927/100000)⟩, ⟨78, true, (29927/100000)⟩, ⟨18, true, (184903/500000)⟩, ⟨48, true, (297339/1000000)⟩, ⟨257, true, (56707/500000)⟩, ⟨46, true, (111339/1000000)⟩, ⟨67, true, (11327/100000)⟩, ⟨467, true, (31743/250000)⟩, ⟨256, true, (116727/1000000)⟩, ⟨16, true, (91903/500000)⟩, ⟨36, true, (12109/100000)⟩, ⟨136, true, (125581/1000000)⟩, ⟨56, true, (140499/1000000)⟩, ⟨479, true, (1433/12500)⟩, ⟨137, true, (7921/50000)⟩, ⟨127, true, (70477/500000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨378, false, (103830888981/200000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨138, false, (33521570774087/50200000000000)⟩, ⟨348, false, (26607479574087/100400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨78, false, (62311255624859/100400000000000)⟩, ⟨19, false, (14501817099/63001000000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (15551067881/126002000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31, 33, 34, 35, 38, 40, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 81, 86, 88, 89, 90, 92, 93, 94, 95, 96, 100, 101, 102, 103, 104, 105, 107, 108, 113, 114, 115, 116, 118, 120, 121, 123, 124, 128, 130, 132, 133, 134, 135, 136, 137, 138] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [78], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 78, 32, 30, 23, 81, 71], ⟨468, true, (114681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [58, 0, 94, 26, 104, 20, 91], ⟨236, true, (124069/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [58, 35, 94, 7, 101, 89, 18], ⟨267, true, (31859/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [56, 69, 96, 32, 97, 53], ⟨69, false, (315797/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [57, 70, 97, 33, 100, 76, 75], ⟨456, true, (27003/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [58, 71, 98, 34, 57, 43], ⟨169, false, (4309/10000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [59, 72, 99, 35, 97, 12], ⟨689, true, (123529/1000000)⟩⟩]
def state6 : List Endpoint := [⟨689, true, (123529/1000000)⟩, ⟨169, false, (4309/10000)⟩, ⟨456, true, (27003/250000)⟩, ⟨69, false, (315797/500000)⟩, ⟨267, true, (31859/250000)⟩, ⟨236, true, (124069/1000000)⟩, ⟨468, true, (114681/1000000)⟩, ⟨345, false, (153/500)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 68, 99, 33, 103, 2, 77], ⟨457, true, (13577/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [4, 69, 100, 34, 99, 1], ⟨789, true, (60189/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [60, 71, 102, 35, 105, 1, 80], ⟨456, true, (54491/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [60, 3, 30, 103, 107, 94], ⟨268, true, (93423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [61, 2, 103, 32, 114, 101, 29], ⟨237, true, (179711/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 94, 99, 10, 36, 25, 4], ⟨567, true, (135149/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [61, 91, 41, 11, 99, 94, 84], ⟨468, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [61, 87, 99, 2, 98, 24], ⟨789, true, (123529/1000000)⟩⟩]
def state7 : List Endpoint := [⟨789, true, (123529/1000000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (135149/1000000)⟩, ⟨237, true, (179711/1000000)⟩, ⟨268, true, (93423/1000000)⟩, ⟨456, true, (54491/500000)⟩, ⟨789, true, (60189/500000)⟩, ⟨457, true, (13577/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 1, 4, 102, 113, 20, 36], ⟨67, true, (1109/8000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [61, 1, 101, 33, 116, 38, 110], ⟨17, true, (12237/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [61, 26, 48, 99, 29, 87, 85], ⟨569, true, (175211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [62, 87, 52, 32, 54, 19], ⟨357, false, (594173/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [63, 88, 53, 33, 98, 91], ⟨157, true, (95959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 89, 54, 34, 32, 90, 88], ⟨579, true, (117429/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [36, 48, 98, 103, 24, 109, 56], ⟨126, true, (57189/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [37, 49, 99, 104, 105, 56], ⟨136, true, (15853/125000)⟩⟩]
def state8 : List Endpoint := [⟨136, true, (15853/125000)⟩, ⟨126, true, (57189/250000)⟩, ⟨579, true, (117429/1000000)⟩, ⟨157, true, (95959/1000000)⟩, ⟨357, false, (594173/1000000)⟩, ⟨569, true, (175211/1000000)⟩, ⟨17, true, (12237/100000)⟩, ⟨67, true, (1109/8000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨136, true, (15853/125000)⟩, ⟨126, true, (57189/250000)⟩, ⟨579, true, (117429/1000000)⟩, ⟨157, true, (95959/1000000)⟩, ⟨357, false, (594173/1000000)⟩, ⟨569, true, (175211/1000000)⟩, ⟨17, true, (12237/100000)⟩, ⟨67, true, (1109/8000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨567, true, (135149/1000000)⟩, ⟨268, true, (93423/1000000)⟩, ⟨456, true, (54491/500000)⟩, ⟨457, true, (13577/125000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨169, false, (4309/10000)⟩, ⟨69, false, (315797/500000)⟩, ⟨267, true, (31859/250000)⟩, ⟨236, true, (124069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (11353/40000)⟩, ⟨489, true, (163927/1000000)⟩, ⟨156, true, (146059/500000)⟩, ⟨148, true, (343291/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨138, true, (311581/1000000)⟩, ⟨357, true, (146059/500000)⟩, ⟨239, true, (340453/1000000)⟩, ⟨18, true, (184903/500000)⟩, ⟨137, true, (7921/50000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨378, false, (103830888981/200000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨138, false, (33521570774087/50200000000000)⟩, ⟨348, false, (26607479574087/100400000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (15551067881/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 34, 36, 41, 45, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 123, 124, 125, 126] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [19, 23, 0, 68, 71, 61, 24], ⟨468, true, (119851/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [20, 4, 31, 28, 90, 88, 87], ⟨27, true, (21577/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [21, 5, 32, 29, 73, 63, 26], ⟨478, true, (8867/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [7, 12, 70, 71, 92, 90, 1], ⟨26, true, (108079/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [8, 13, 71, 72, 73, 34], ⟨136, true, (6671/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [40, 57, 71, 72, 25, 11, 34], ⟨16, true, (194753/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [40, 60, 3, 65, 94, 92, 91], ⟨27, true, (22243/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,8, true⟩, [41, 61, 4, 66, 55, 52], ⟨78, false, (600791/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (600791/1000000)⟩, ⟨27, true, (22243/200000)⟩, ⟨16, true, (194753/1000000)⟩, ⟨136, true, (6671/50000)⟩, ⟨26, true, (108079/1000000)⟩, ⟨478, true, (8867/50000)⟩, ⟨27, true, (21577/200000)⟩, ⟨468, true, (119851/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [42, 62, 5, 67, 47, 79], ⟨347, false, (575937/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [43, 63, 6, 68, 40, 28, 41], ⟨357, false, (272273/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [44, 64, 7, 69, 82, 36], ⟨137, true, (6549/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [45, 65, 8, 70, 49, 48], ⟨378, false, (98693/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [26, 63, 65, 69, 33, 29, 40], ⟨237, true, (821/4000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [27, 64, 66, 70, 37, 12, 35], ⟨478, true, (44397/250000)⟩⟩, ⟨.polynomial 48, [97, 94, 16], ⟨59, true, (303429/1000000)⟩⟩, ⟨.polynomial 49, [9, 96, 71], ⟨18, true, (380753/1000000)⟩⟩]
def state10 : List Endpoint := [⟨18, true, (380753/1000000)⟩, ⟨59, true, (303429/1000000)⟩, ⟨478, true, (44397/250000)⟩, ⟨237, true, (821/4000)⟩, ⟨378, false, (98693/200000)⟩, ⟨137, true, (6549/40000)⟩, ⟨357, false, (272273/500000)⟩, ⟨347, false, (575937/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 50, [23, 96, 67], ⟨69, true, (2597/8000)⟩⟩, ⟨.polynomial 51, [4, 91, 80], ⟨239, true, (313/800)⟩⟩, ⟨.polynomial 52, [19, 28, 74], ⟨128, true, (415179/1000000)⟩⟩, ⟨.polynomial 53, [35, 93, 70], ⟨269, true, (78359/250000)⟩⟩, ⟨.polynomial 54, [88, 87, 29], ⟨357, true, (321149/1000000)⟩⟩, ⟨.polynomial 55, [89, 86, 26], ⟨359, true, (361211/1000000)⟩⟩, ⟨.polynomial 56, [17, 88, 78], ⟨138, true, (15971/50000)⟩⟩, ⟨.polynomial 57, [89, 88, 36], ⟨389, true, (309529/1000000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (309529/1000000)⟩, ⟨138, true, (15971/50000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (321149/1000000)⟩, ⟨269, true, (78359/250000)⟩, ⟨128, true, (415179/1000000)⟩, ⟨239, true, (313/800)⟩, ⟨69, true, (2597/8000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [83, 10, 78], ⟨148, true, (90897/250000)⟩⟩, ⟨.polynomial 59, [56, 20, 97, 93, 44], ⟨346, true, (94937/1000000)⟩⟩, ⟨.polynomial 0, [57, 3, 97, 95, 65], ⟨358, true, (122143/1000000)⟩⟩, ⟨.polynomial 60, [96, 94, 95, 16, 17], ⟨136, true, (73243/500000)⟩⟩, ⟨.polynomial 61, [1, 88, 6, 89, 46], ⟨589, true, (146901/1000000)⟩⟩, ⟨.polynomial 2, [105, 83, 10, 88, 63], ⟨127, true, (154873/1000000)⟩⟩, ⟨.polynomial 62, [99, 89, 19, 92, 69], ⟨157, true, (48353/500000)⟩⟩, ⟨.polynomial 3, [103, 85, 8, 90, 65], ⟨137, true, (165001/1000000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (165001/1000000)⟩, ⟨157, true, (48353/500000)⟩, ⟨127, true, (154873/1000000)⟩, ⟨589, true, (146901/1000000)⟩, ⟨136, true, (73243/500000)⟩, ⟨358, true, (122143/1000000)⟩, ⟨346, true, (94937/1000000)⟩, ⟨148, true, (90897/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [113, 40, 111, 84, 24], ⟨689, true, (2531/20000)⟩⟩, ⟨.polynomial 8, [107, 9, 106, 96, 75], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 14, [90, 122, 115, 110, 18, 109, 75], ⟨16, true, (50677/250000)⟩⟩, ⟨.polynomial 64, [119, 3, 47, 55, 118, 107, 54], ⟨47, true, (72219/500000)⟩⟩, ⟨.polynomial 65, [113, 8, 47, 57, 111, 105, 75], ⟨256, true, (4311/31250)⟩⟩, ⟨.polynomial 17, [62, 100, 94, 107, 96, 102, 73], ⟨467, true, (13251/100000)⟩⟩, ⟨.polynomial 20, [89, 22, 118, 94, 21, 92, 71], ⟨67, true, (138913/1000000)⟩⟩, ⟨.polynomial 22, [90, 20, 113, 95, 19, 93, 72], ⟨267, true, (35739/250000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (35739/250000)⟩, ⟨67, true, (138913/1000000)⟩, ⟨467, true, (13251/100000)⟩, ⟨256, true, (4311/31250)⟩, ⟨47, true, (72219/500000)⟩, ⟨16, true, (50677/250000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨689, true, (2531/20000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨267, true, (35739/250000)⟩, ⟨67, true, (138913/1000000)⟩, ⟨467, true, (13251/100000)⟩, ⟨256, true, (4311/31250)⟩, ⟨47, true, (72219/500000)⟩, ⟨16, true, (50677/250000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨689, true, (2531/20000)⟩, ⟨137, true, (165001/1000000)⟩, ⟨157, true, (48353/500000)⟩, ⟨127, true, (154873/1000000)⟩, ⟨589, true, (146901/1000000)⟩, ⟨136, true, (73243/500000)⟩, ⟨346, true, (94937/1000000)⟩, ⟨148, true, (90897/250000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (321149/1000000)⟩, ⟨239, true, (313/800)⟩, ⟨59, true, (303429/1000000)⟩, ⟨378, false, (98693/200000)⟩, ⟨357, false, (272273/500000)⟩, ⟨347, false, (575937/1000000)⟩, ⟨78, false, (600791/1000000)⟩, ⟨27, true, (22243/200000)⟩, ⟨26, true, (108079/1000000)⟩, ⟨468, true, (119851/1000000)⟩, ⟨17, true, (12237/100000)⟩, ⟨567, true, (135149/1000000)⟩, ⟨268, true, (93423/1000000)⟩, ⟨456, true, (54491/500000)⟩, ⟨169, false, (4309/10000)⟩, ⟨69, false, (315797/500000)⟩, ⟨236, true, (124069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨489, true, (163927/1000000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (15551067881/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 22, 25, 28, 30, 31, 32, 33, 36, 39, 46, 49, 50, 51, 54, 55, 57, 58, 59, 62, 71, 73, 74, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 23, [85, 7, 73, 76, 24, 35, 40], ⟨46, true, (59519/500000)⟩⟩, ⟨.polynomial 24, [85, 7, 81, 72, 24, 12, 45], ⟨257, true, (6001/50000)⟩⟩, ⟨.polynomial 66, [82, 28, 11], ⟨15, true, (78019/250000)⟩⟩, ⟨.polynomial 26, [8, 81, 58], ⟨18, true, (97177/250000)⟩⟩, ⟨.polynomial 27, [5, 82, 55], ⟨78, true, (324913/1000000)⟩⟩, ⟨.polynomial 28, [6, 82, 55], ⟨69, true, (324913/1000000)⟩⟩, ⟨.polynomial 29, [38, 79, 19], ⟨234, true, (156003/500000)⟩⟩, ⟨.polynomial 31, [7, 35, 58], ⟨278, true, (329379/1000000)⟩⟩]
def state14 : List Endpoint := [⟨278, true, (329379/1000000)⟩, ⟨234, true, (156003/500000)⟩, ⟨69, true, (324913/1000000)⟩, ⟨78, true, (324913/1000000)⟩, ⟨18, true, (97177/250000)⟩, ⟨15, true, (78019/250000)⟩, ⟨257, true, (6001/50000)⟩, ⟨46, true, (59519/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [8, 80, 58], ⟨269, true, (82239/250000)⟩⟩, ⟨.polynomial 34, [22, 75, 11], ⟨347, true, (320447/1000000)⟩⟩, ⟨.polynomial 37, [22, 75, 65], ⟨138, true, (166243/500000)⟩⟩, ⟨.polynomial 38, [76, 75, 18], ⟨389, true, (6251/20000)⟩⟩, ⟨.polynomial 39, [70, 14, 68], ⟨146, true, (31851/100000)⟩⟩, ⟨.polynomial 41, [22, 40, 69], ⟨156, true, (64971/200000)⟩⟩, ⟨.polynomial 67, [77, 34], ⟨358, true, (130487/1000000)⟩⟩, ⟨.polynomial 44, [29, 52], ⟨489, true, (173619/1000000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (173619/1000000)⟩, ⟨358, true, (130487/1000000)⟩, ⟨156, true, (64971/200000)⟩, ⟨146, true, (31851/100000)⟩, ⟨389, true, (6251/20000)⟩, ⟨138, true, (166243/500000)⟩, ⟨347, true, (320447/1000000)⟩, ⟨269, true, (82239/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [9], ⟨123, true, (156003/500000)⟩⟩, ⟨.polynomial 46, [14], ⟨13, true, (78019/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [66, 76, 44, 22, 36, 77, 75], ⟨579, true, (118989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [66, 44, 97, 18, 105, 12, 94], ⟨236, true, (128657/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 29, 46, 100, 19, 49, 7], ⟨467, true, (6999/50000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 2, 98, 101, 45, 24, 12], ⟨267, true, (35853/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 72, 99, 23, 103, 51, 81], ⟨457, true, (54379/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [45, 74, 101, 24, 104, 0, 83], ⟨456, true, (27383/250000)⟩⟩]
def state16 : List Endpoint := [⟨456, true, (27383/250000)⟩, ⟨457, true, (54379/500000)⟩, ⟨267, true, (35853/250000)⟩, ⟨467, true, (6999/50000)⟩, ⟨236, true, (128657/1000000)⟩, ⟨579, true, (118989/1000000)⟩, ⟨13, true, (78019/250000)⟩, ⟨123, true, (156003/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [46, 75, 102, 25, 100, 30], ⟨689, true, (63307/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [69, 0, 19, 103, 107, 96], ⟨268, true, (93869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 32, 103, 21, 112, 101, 43], ⟨237, true, (103233/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 40, 100, 7, 25, 43, 4], ⟨567, true, (70153/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [70, 90, 100, 1, 99, 16], ⟨789, true, (31079/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [70, 54, 3, 102, 52, 33, 24], ⟨67, true, (7857/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [70, 1, 102, 22, 113, 26, 109], ⟨17, true, (199/1600)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [70, 18, 43, 44, 46, 90, 88], ⟨569, true, (38093/200000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (38093/200000)⟩, ⟨17, true, (199/1600)⟩, ⟨67, true, (7857/50000)⟩, ⟨789, true, (31079/250000)⟩, ⟨567, true, (70153/500000)⟩, ⟨237, true, (103233/500000)⟩, ⟨268, true, (93869/1000000)⟩, ⟨689, true, (63307/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨569, true, (38093/200000)⟩, ⟨17, true, (199/1600)⟩, ⟨67, true, (7857/50000)⟩, ⟨789, true, (31079/250000)⟩, ⟨567, true, (70153/500000)⟩, ⟨268, true, (93869/1000000)⟩, ⟨689, true, (63307/500000)⟩, ⟨456, true, (27383/250000)⟩, ⟨267, true, (35853/250000)⟩, ⟨467, true, (6999/50000)⟩, ⟨236, true, (128657/1000000)⟩, ⟨13, true, (78019/250000)⟩, ⟨123, true, (156003/500000)⟩, ⟨489, true, (173619/1000000)⟩, ⟨358, true, (130487/1000000)⟩, ⟨156, true, (64971/200000)⟩, ⟨138, true, (166243/500000)⟩, ⟨347, true, (320447/1000000)⟩, ⟨18, true, (97177/250000)⟩, ⟨137, true, (165001/1000000)⟩, ⟨127, true, (154873/1000000)⟩, ⟨136, true, (73243/500000)⟩, ⟨346, true, (94937/1000000)⟩, ⟨148, true, (90897/250000)⟩, ⟨357, true, (321149/1000000)⟩, ⟨239, true, (313/800)⟩, ⟨378, false, (98693/200000)⟩, ⟨357, false, (272273/500000)⟩, ⟨347, false, (575937/1000000)⟩, ⟨78, false, (600791/1000000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨69, false, (315797/500000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (15551067881/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 28, 40, 42, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [38, 55, 19, 17, 65, 58], ⟨157, true, (48443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [29, 10, 64, 23, 13, 72, 21], ⟨126, true, (63653/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [36, 17, 23, 66, 68, 59, 25], ⟨468, true, (30507/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 2, 22, 27, 69, 60, 26], ⟨478, true, (193241/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [31, 8, 67, 68, 87, 85, 34], ⟨26, true, (55011/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [32, 9, 68, 69, 70, 24], ⟨136, true, (9169/62500)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [32, 54, 68, 69, 17, 7, 24], ⟨16, true, (104783/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [44, 57, 3, 62, 42, 41, 21], ⟨357, false, (541691/1000000)⟩⟩]
def state18 : List Endpoint := [⟨357, false, (541691/1000000)⟩, ⟨16, true, (104783/500000)⟩, ⟨136, true, (9169/62500)⟩, ⟨26, true, (55011/500000)⟩, ⟨478, true, (193241/1000000)⟩, ⟨468, true, (30507/250000)⟩, ⟨126, true, (63653/250000)⟩, ⟨157, true, (48443/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 58, 4, 63, 75, 24], ⟨137, true, (20891/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [40, 56, 58, 62, 21, 19, 34], ⟨237, true, (224903/1000000)⟩⟩, ⟨.polynomial 49, [3, 85, 62], ⟨18, true, (197783/500000)⟩⟩, ⟨.polynomial 50, [13, 85, 58], ⟨69, true, (17157/50000)⟩⟩, ⟨.polynomial 68, [14, 87, 60], ⟨78, true, (17157/50000)⟩⟩, ⟨.polynomial 51, [3, 82, 72], ⟨239, true, (410903/1000000)⟩⟩, ⟨.polynomial 52, [12, 19, 66], ⟨128, true, (441481/1000000)⟩⟩, ⟨.polynomial 53, [23, 84, 62], ⟨269, true, (82353/250000)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (82353/250000)⟩, ⟨128, true, (441481/1000000)⟩, ⟨239, true, (410903/1000000)⟩, ⟨78, true, (17157/50000)⟩, ⟨69, true, (17157/50000)⟩, ⟨18, true, (197783/500000)⟩, ⟨237, true, (224903/1000000)⟩, ⟨137, true, (20891/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [80, 79, 20], ⟨357, true, (163153/500000)⟩⟩, ⟨.polynomial 55, [81, 78, 17], ⟨359, true, (75293/200000)⟩⟩, ⟨.polynomial 56, [12, 80, 70], ⟨138, true, (10397/31250)⟩⟩, ⟨.polynomial 57, [81, 80, 25], ⟨389, true, (156307/500000)⟩⟩, ⟨.polynomial 69, [75, 29, 73], ⟨146, true, (16299/50000)⟩⟩, ⟨.polynomial 58, [76, 17, 71], ⟨148, true, (379241/1000000)⟩⟩, ⟨.polynomial 59, [57, 16, 89, 86, 56], ⟨346, true, (6061/62500)⟩⟩, ⟨.polynomial 60, [88, 86, 87, 14, 15], ⟨136, true, (73921/500000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (73921/500000)⟩, ⟨346, true, (6061/62500)⟩, ⟨148, true, (379241/1000000)⟩, ⟨146, true, (16299/50000)⟩, ⟨389, true, (156307/500000)⟩, ⟨138, true, (10397/31250)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (163153/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [38, 80, 6, 81, 57], ⟨589, true, (154073/1000000)⟩⟩, ⟨.polynomial 2, [96, 75, 10, 80, 62], ⟨127, true, (31831/200000)⟩⟩, ⟨.polynomial 62, [91, 81, 17, 84, 64], ⟨157, true, (48593/500000)⟩⟩, ⟨.polynomial 3, [94, 77, 8, 82, 64], ⟨137, true, (41791/250000)⟩⟩, ⟨.polynomial 63, [103, 31, 101, 76, 57], ⟨689, true, (126671/1000000)⟩⟩, ⟨.polynomial 8, [98, 9, 97, 88, 70], ⟨789, true, (31081/250000)⟩⟩, ⟨.polynomial 22, [77, 15, 99, 82, 14, 80, 66], ⟨267, true, (18789/125000)⟩⟩, ⟨.polynomial 23, [113, 2, 101, 104, 26, 44, 70], ⟨46, true, (60321/500000)⟩⟩]
def state21 : List Endpoint := [⟨46, true, (60321/500000)⟩, ⟨267, true, (18789/125000)⟩, ⟨789, true, (31081/250000)⟩, ⟨689, true, (126671/1000000)⟩, ⟨137, true, (41791/250000)⟩, ⟨157, true, (48593/500000)⟩, ⟨127, true, (31831/200000)⟩, ⟨589, true, (154073/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [113, 2, 109, 100, 62, 7, 75], ⟨257, true, (121031/1000000)⟩⟩, ⟨.polynomial 66, [110, 34, 6], ⟨15, true, (314561/1000000)⟩⟩, ⟨.polynomial 29, [44, 104, 11], ⟨234, true, (318633/1000000)⟩⟩, ⟨.polynomial 31, [4, 40, 83], ⟨278, true, (337181/1000000)⟩⟩, ⟨.polynomial 32, [5, 105, 83], ⟨269, true, (42039/125000)⟩⟩, ⟨.polynomial 34, [14, 100, 46], ⟨347, true, (82489/250000)⟩⟩, ⟨.polynomial 37, [14, 100, 90], ⟨138, true, (166921/500000)⟩⟩, ⟨.polynomial 38, [101, 100, 10], ⟨389, true, (312671/1000000)⟩⟩]
def state22 : List Endpoint := [⟨389, true, (312671/1000000)⟩, ⟨138, true, (166921/500000)⟩, ⟨347, true, (82489/250000)⟩, ⟨269, true, (42039/125000)⟩, ⟨278, true, (337181/1000000)⟩, ⟨234, true, (318633/1000000)⟩, ⟨15, true, (314561/1000000)⟩, ⟨257, true, (121031/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨389, true, (312671/1000000)⟩, ⟨138, true, (166921/500000)⟩, ⟨347, true, (82489/250000)⟩, ⟨269, true, (42039/125000)⟩, ⟨278, true, (337181/1000000)⟩, ⟨234, true, (318633/1000000)⟩, ⟨15, true, (314561/1000000)⟩, ⟨257, true, (121031/1000000)⟩, ⟨46, true, (60321/500000)⟩, ⟨789, true, (31081/250000)⟩, ⟨137, true, (41791/250000)⟩, ⟨157, true, (48593/500000)⟩, ⟨127, true, (31831/200000)⟩, ⟨136, true, (73921/500000)⟩, ⟨346, true, (6061/62500)⟩, ⟨148, true, (379241/1000000)⟩, ⟨146, true, (16299/50000)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (163153/500000)⟩, ⟨239, true, (410903/1000000)⟩, ⟨78, true, (17157/50000)⟩, ⟨69, true, (17157/50000)⟩, ⟨18, true, (197783/500000)⟩, ⟨237, true, (224903/1000000)⟩, ⟨357, false, (541691/1000000)⟩, ⟨468, true, (30507/250000)⟩, ⟨17, true, (199/1600)⟩, ⟨67, true, (7857/50000)⟩, ⟨567, true, (70153/500000)⟩, ⟨456, true, (27383/250000)⟩, ⟨378, false, (98693/200000)⟩, ⟨347, false, (575937/1000000)⟩, ⟨78, false, (600791/1000000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨69, false, (315797/500000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (15551067881/126002000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 22, 23, 26, 27, 28, 29, 30, 32, 37, 41, 42, 44, 47, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 41, [11, 28, 56], ⟨156, true, (82623/250000)⟩⟩, ⟨.polynomial 43, [21, 49], ⟨47, true, (75773/500000)⟩⟩, ⟨.polynomial 67, [65, 26], ⟨358, true, (65633/500000)⟩⟩, ⟨.polynomial 44, [18, 42], ⟨489, true, (90547/500000)⟩⟩, ⟨.polynomial 45, [9], ⟨123, true, (318633/1000000)⟩⟩, ⟨.polynomial 46, [11], ⟨13, true, (314561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [54, 31, 84, 14, 92, 11, 81], ⟨236, true, (16217/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [54, 18, 33, 87, 15, 36, 23], ⟨467, true, (141667/1000000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (141667/1000000)⟩, ⟨236, true, (16217/125000)⟩, ⟨13, true, (314561/1000000)⟩, ⟨123, true, (318633/1000000)⟩, ⟨489, true, (90547/500000)⟩, ⟨358, true, (65633/500000)⟩, ⟨47, true, (75773/500000)⟩, ⟨156, true, (82623/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [43, 58, 85, 35, 89, 37, 67], ⟨457, true, (108839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [41, 60, 87, 36, 90, 0, 69], ⟨456, true, (13693/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [42, 61, 88, 37, 86, 19], ⟨689, true, (126673/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [57, 0, 32, 89, 93, 82], ⟨268, true, (46939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 26, 85, 5, 19, 30, 3], ⟨567, true, (70637/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [57, 75, 85, 36, 84, 13], ⟨789, true, (124331/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [57, 39, 2, 87, 47, 12, 34], ⟨67, true, (161859/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [57, 1, 87, 19, 98, 37, 94], ⟨17, true, (125103/1000000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (125103/1000000)⟩, ⟨67, true, (161859/1000000)⟩, ⟨789, true, (124331/1000000)⟩, ⟨567, true, (70637/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨689, true, (126673/1000000)⟩, ⟨456, true, (13693/125000)⟩, ⟨457, true, (108839/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [57, 32, 29, 30, 33, 75, 73], ⟨569, true, (24803/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 75, 27, 19, 85, 78], ⟨157, true, (97191/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [49, 10, 84, 32, 13, 92, 30], ⟨126, true, (259239/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [56, 18, 32, 86, 88, 79, 34], ⟨468, true, (123707/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 2, 30, 38, 89, 80, 35], ⟨478, true, (200743/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [45, 8, 87, 88, 107, 105, 54], ⟨26, true, (110111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [46, 9, 88, 89, 90, 32], ⟨136, true, (18481/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [53, 74, 88, 89, 17, 7, 45], ⟨16, true, (211781/1000000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (211781/1000000)⟩, ⟨136, true, (18481/125000)⟩, ⟨26, true, (110111/1000000)⟩, ⟨478, true, (200743/1000000)⟩, ⟨468, true, (123707/1000000)⟩, ⟨126, true, (259239/1000000)⟩, ⟨157, true, (97191/1000000)⟩, ⟨569, true, (24803/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨16, true, (211781/1000000)⟩, ⟨136, true, (18481/125000)⟩, ⟨26, true, (110111/1000000)⟩, ⟨478, true, (200743/1000000)⟩, ⟨468, true, (123707/1000000)⟩, ⟨126, true, (259239/1000000)⟩, ⟨569, true, (24803/125000)⟩, ⟨17, true, (125103/1000000)⟩, ⟨67, true, (161859/1000000)⟩, ⟨789, true, (124331/1000000)⟩, ⟨567, true, (70637/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨689, true, (126673/1000000)⟩, ⟨456, true, (13693/125000)⟩, ⟨467, true, (141667/1000000)⟩, ⟨236, true, (16217/125000)⟩, ⟨123, true, (318633/1000000)⟩, ⟨489, true, (90547/500000)⟩, ⟨358, true, (65633/500000)⟩, ⟨138, true, (166921/500000)⟩, ⟨269, true, (42039/125000)⟩, ⟨239, true, (410903/1000000)⟩, ⟨378, false, (98693/200000)⟩, ⟨78, false, (600791/1000000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨69, false, (315797/500000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (107610944929/126002000000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 25, 27, 43, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [31, 44, 3, 49, 29, 28, 18], ⟨357, false, (135391/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [32, 45, 4, 50, 62, 20], ⟨137, true, (167349/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [27, 43, 45, 49, 18, 17, 23], ⟨237, true, (57797/250000)⟩⟩, ⟨.polynomial 49, [3, 71, 49], ⟨18, true, (397781/1000000)⟩⟩, ⟨.polynomial 68, [12, 72, 46], ⟨78, true, (347859/1000000)⟩⟩, ⟨.polynomial 51, [2, 68, 58], ⟨239, true, (104297/250000)⟩⟩, ⟨.polynomial 52, [11, 17, 52], ⟨128, true, (446117/1000000)⟩⟩, ⟨.polynomial 54, [65, 64, 17], ⟨357, true, (163637/500000)⟩⟩]
def state26 : List Endpoint := [⟨357, true, (163637/500000)⟩, ⟨128, true, (446117/1000000)⟩, ⟨239, true, (104297/250000)⟩, ⟨78, true, (347859/1000000)⟩, ⟨18, true, (397781/1000000)⟩, ⟨237, true, (57797/250000)⟩, ⟨137, true, (167349/1000000)⟩, ⟨357, false, (135391/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 55, [66, 63, 14], ⟨359, true, (48053/125000)⟩⟩, ⟨.polynomial 56, [10, 65, 55], ⟨138, true, (41731/125000)⟩⟩, ⟨.polynomial 57, [66, 65, 22], ⟨389, true, (312673/1000000)⟩⟩, ⟨.polynomial 69, [60, 25, 58], ⟨146, true, (327667/1000000)⟩⟩, ⟨.polynomial 58, [61, 15, 56], ⟨148, true, (386743/1000000)⟩⟩, ⟨.polynomial 59, [42, 14, 74, 71, 41], ⟨346, true, (1518/15625)⟩⟩, ⟨.polynomial 60, [73, 71, 72, 12, 13], ⟨136, true, (29583/200000)⟩⟩, ⟨.polynomial 61, [33, 65, 6, 66, 42], ⟨589, true, (156729/1000000)⟩⟩]
def state27 : List Endpoint := [⟨589, true, (156729/1000000)⟩, ⟨136, true, (29583/200000)⟩, ⟨346, true, (1518/15625)⟩, ⟨148, true, (386743/1000000)⟩, ⟨146, true, (327667/1000000)⟩, ⟨389, true, (312673/1000000)⟩, ⟨138, true, (41731/125000)⟩, ⟨359, true, (48053/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 62, [75, 65, 14, 68, 48], ⟨157, true, (97217/1000000)⟩⟩, ⟨.polynomial 3, [78, 61, 7, 66, 48], ⟨137, true, (3347/20000)⟩⟩, ⟨.polynomial 63, [86, 27, 84, 60, 41], ⟨689, true, (63337/500000)⟩⟩, ⟨.polynomial 8, [82, 8, 81, 72, 54], ⟨789, true, (31083/250000)⟩⟩, ⟨.polynomial 22, [61, 13, 83, 66, 40, 64, 50], ⟨267, true, (152319/1000000)⟩⟩, ⟨.polynomial 23, [95, 2, 85, 87, 23, 38, 54], ⟨46, true, (121599/1000000)⟩⟩, ⟨.polynomial 24, [95, 2, 92, 84, 46, 6, 59], ⟨257, true, (121379/1000000)⟩⟩, ⟨.polynomial 66, [93, 30, 6], ⟨15, true, (7883/25000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (7883/25000)⟩, ⟨257, true, (121379/1000000)⟩, ⟨46, true, (121599/1000000)⟩, ⟨267, true, (152319/1000000)⟩, ⟨789, true, (31083/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨137, true, (3347/20000)⟩, ⟨157, true, (97217/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 29, [39, 88, 10], ⟨234, true, (19993/62500)⟩⟩, ⟨.polynomial 31, [4, 36, 67], ⟨278, true, (339197/1000000)⟩⟩, ⟨.polynomial 37, [11, 82, 72], ⟨138, true, (66783/200000)⟩⟩, ⟨.polynomial 41, [10, 37, 74], ⟨156, true, (331491/1000000)⟩⟩, ⟨.polynomial 42, [72, 71, 8], ⟨189, true, (77583/250000)⟩⟩, ⟨.polynomial 43, [24, 68], ⟨47, true, (15363/100000)⟩⟩, ⟨.polynomial 67, [84, 29], ⟨358, true, (1313/10000)⟩⟩, ⟨.polynomial 44, [18, 61], ⟨489, true, (46169/250000)⟩⟩]
def state29 : List Endpoint := [⟨489, true, (46169/250000)⟩, ⟨358, true, (1313/10000)⟩, ⟨47, true, (15363/100000)⟩, ⟨189, true, (77583/250000)⟩, ⟨156, true, (331491/1000000)⟩, ⟨138, true, (66783/200000)⟩, ⟨278, true, (339197/1000000)⟩, ⟨234, true, (19993/62500)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 45, [7], ⟨123, true, (19993/62500)⟩⟩, ⟨.polynomial 46, [9], ⟨13, true, (7883/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 38, 102, 12, 109, 9, 99], ⟨236, true, (129941/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [73, 18, 42, 105, 13, 48, 23], ⟨467, true, (28411/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [62, 77, 103, 44, 107, 49, 86], ⟨457, true, (108841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [60, 79, 105, 45, 108, 0, 88], ⟨456, true, (21909/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 24, 102, 3, 15, 30, 1], ⟨567, true, (70733/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [73, 43, 50, 103, 63, 9, 34], ⟨67, true, (163127/1000000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (163127/1000000)⟩, ⟨567, true, (70733/500000)⟩, ⟨456, true, (21909/200000)⟩, ⟨457, true, (108841/1000000)⟩, ⟨467, true, (28411/200000)⟩, ⟨236, true, (129941/1000000)⟩, ⟨13, true, (7883/25000)⟩, ⟨123, true, (19993/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨67, true, (163127/1000000)⟩, ⟨567, true, (70733/500000)⟩, ⟨456, true, (21909/200000)⟩, ⟨457, true, (108841/1000000)⟩, ⟨467, true, (28411/200000)⟩, ⟨236, true, (129941/1000000)⟩, ⟨13, true, (7883/25000)⟩, ⟨123, true, (19993/62500)⟩, ⟨489, true, (46169/250000)⟩, ⟨358, true, (1313/10000)⟩, ⟨47, true, (15363/100000)⟩, ⟨189, true, (77583/250000)⟩, ⟨156, true, (331491/1000000)⟩, ⟨138, true, (66783/200000)⟩, ⟨278, true, (339197/1000000)⟩, ⟨789, true, (31083/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨137, true, (3347/20000)⟩, ⟨157, true, (97217/1000000)⟩, ⟨136, true, (29583/200000)⟩, ⟨346, true, (1518/15625)⟩, ⟨148, true, (386743/1000000)⟩, ⟨146, true, (327667/1000000)⟩, ⟨359, true, (48053/125000)⟩, ⟨357, true, (163637/500000)⟩, ⟨239, true, (104297/250000)⟩, ⟨18, true, (397781/1000000)⟩, ⟨357, false, (135391/250000)⟩, ⟨268, true, (46939/500000)⟩, ⟨378, false, (98693/200000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 25, 26, 27, 28, 31, 32, 34, 36, 39, 51, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114, 115] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [38, 15, 64, 14, 71, 26, 69], ⟨17, true, (62669/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [38, 23, 20, 21, 24, 54, 52], ⟨569, true, (40389/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [35, 14, 21, 62, 36, 65], ⟨346, true, (48581/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [36, 15, 22, 63, 65, 57, 24], ⟨468, true, (3891/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 22, 21, 28, 66, 58, 25], ⟨478, true, (101947/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [32, 6, 64, 65, 79, 77, 35], ⟨26, true, (22023/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [35, 51, 64, 65, 12, 5, 32], ⟨16, true, (26561/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [43, 54, 2, 59, 41, 40, 16], ⟨357, false, (270779/500000)⟩⟩]
def state31 : List Endpoint := [⟨357, false, (270779/500000)⟩, ⟨16, true, (26561/125000)⟩, ⟨26, true, (22023/200000)⟩, ⟨478, true, (101947/500000)⟩, ⟨468, true, (3891/31250)⟩, ⟨346, true, (48581/500000)⟩, ⟨569, true, (40389/200000)⟩, ⟨17, true, (62669/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [44, 55, 3, 60, 71, 21], ⟨137, true, (167361/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [40, 53, 55, 59, 16, 14, 34], ⟨237, true, (58233/250000)⟩⟩, ⟨.polynomial 70, [20, 9, 62], ⟨14, true, (5812/15625)⟩⟩, ⟨.polynomial 49, [4, 79, 60], ⟨18, true, (49811/125000)⟩⟩, ⟨.polynomial 68, [12, 80, 57], ⟨78, true, (349127/1000000)⟩⟩, ⟨.polynomial 71, [18, 78, 10], ⟨234, true, (320103/1000000)⟩⟩, ⟨.polynomial 51, [4, 78, 70], ⟨239, true, (104733/250000)⟩⟩, ⟨.polynomial 54, [75, 74, 16], ⟨357, true, (163733/500000)⟩⟩]
def state32 : List Endpoint := [⟨357, true, (163733/500000)⟩, ⟨239, true, (104733/250000)⟩, ⟨234, true, (320103/1000000)⟩, ⟨78, true, (349127/1000000)⟩, ⟨18, true, (49811/125000)⟩, ⟨14, true, (5812/15625)⟩, ⟨237, true, (58233/250000)⟩, ⟨137, true, (167361/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [76, 73, 14], ⟨359, true, (77589/200000)⟩⟩, ⟨.polynomial 72, [8, 73, 63], ⟨139, true, (353361/1000000)⟩⟩, ⟨.polynomial 69, [70, 22, 68], ⟨146, true, (65611/200000)⟩⟩, ⟨.polynomial 58, [71, 14, 66], ⟨148, true, (194947/500000)⟩⟩, ⟨.polynomial 60, [81, 79, 80, 11, 12], ⟨136, true, (73959/500000)⟩⟩, ⟨.polynomial 73, [10, 68, 9, 73, 57], ⟨17, true, (62721/500000)⟩⟩, ⟨.polynomial 62, [83, 74, 13, 77, 59], ⟨157, true, (97219/1000000)⟩⟩, ⟨.polynomial 74, [95, 79, 93, 8, 53, 6, 66], ⟨257, true, (60999/500000)⟩⟩]
def state33 : List Endpoint := [⟨257, true, (60999/500000)⟩, ⟨157, true, (97219/1000000)⟩, ⟨17, true, (62721/500000)⟩, ⟨136, true, (73959/500000)⟩, ⟨148, true, (194947/500000)⟩, ⟨146, true, (65611/200000)⟩, ⟨139, true, (353361/1000000)⟩, ⟨359, true, (77589/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 23, [97, 40, 89, 91, 18, 32, 62], ⟨46, true, (2441/20000)⟩⟩, ⟨.polynomial 75, [35, 3, 77], ⟨14, true, (46509/125000)⟩⟩, ⟨.polynomial 66, [96, 4, 3], ⟨15, true, (315661/1000000)⟩⟩, ⟨.polynomial 41, [4, 28, 77], ⟨156, true, (66337/200000)⟩⟩, ⟨.polynomial 43, [15, 70], ⟨47, true, (15419/100000)⟩⟩, ⟨.polynomial 44, [9, 64], ⟨489, true, (186181/1000000)⟩⟩, ⟨.polynomial 45, [16], ⟨123, true, (320103/1000000)⟩⟩, ⟨.polynomial 46, [4], ⟨13, true, (315661/1000000)⟩⟩]
def state34 : List Endpoint := [⟨13, true, (315661/1000000)⟩, ⟨123, true, (320103/1000000)⟩, ⟨489, true, (186181/1000000)⟩, ⟨47, true, (15419/100000)⟩, ⟨156, true, (66337/200000)⟩, ⟨15, true, (315661/1000000)⟩, ⟨14, true, (46509/125000)⟩, ⟨46, true, (2441/20000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨13, true, (315661/1000000)⟩, ⟨123, true, (320103/1000000)⟩, ⟨489, true, (186181/1000000)⟩, ⟨47, true, (15419/100000)⟩, ⟨156, true, (66337/200000)⟩, ⟨14, true, (46509/125000)⟩, ⟨46, true, (2441/20000)⟩, ⟨257, true, (60999/500000)⟩, ⟨157, true, (97219/1000000)⟩, ⟨17, true, (62721/500000)⟩, ⟨136, true, (73959/500000)⟩, ⟨148, true, (194947/500000)⟩, ⟨146, true, (65611/200000)⟩, ⟨139, true, (353361/1000000)⟩, ⟨359, true, (77589/200000)⟩, ⟨357, true, (163733/500000)⟩, ⟨239, true, (104733/250000)⟩, ⟨234, true, (320103/1000000)⟩, ⟨78, true, (349127/1000000)⟩, ⟨18, true, (49811/125000)⟩, ⟨137, true, (167361/1000000)⟩, ⟨357, false, (270779/500000)⟩, ⟨468, true, (3891/31250)⟩, ⟨346, true, (48581/500000)⟩, ⟨456, true, (21909/200000)⟩, ⟨457, true, (108841/1000000)⟩, ⟨189, true, (77583/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨378, false, (98693/200000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨345, true, (133103/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 34, 35, 43, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [42, 22, 66, 6, 72, 17, 64], ⟨236, true, (16247/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 9, 10, 69, 7, 25, 13], ⟨467, true, (142177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [42, 25, 65, 1, 9, 17, 27], ⟨567, true, (8849/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [42, 25, 31, 66, 33, 6, 21], ⟨67, true, (163467/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [41, 16, 14, 27, 18, 57, 55], ⟨569, true, (3178/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [38, 9, 15, 64, 39, 66], ⟨346, true, (97163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [39, 10, 16, 65, 66, 60, 17], ⟨468, true, (2497/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 15, 27, 22, 67, 61, 18], ⟨478, true, (4103/20000)⟩⟩]
def state35 : List Endpoint := [⟨478, true, (4103/20000)⟩, ⟨468, true, (2497/20000)⟩, ⟨346, true, (97163/1000000)⟩, ⟨569, true, (3178/15625)⟩, ⟨67, true, (163467/1000000)⟩, ⟨567, true, (8849/62500)⟩, ⟨467, true, (142177/1000000)⟩, ⟨236, true, (16247/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [29, 5, 66, 67, 80, 78, 38], ⟨26, true, (27529/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [38, 54, 66, 67, 9, 18, 28], ⟨16, true, (851/4000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [46, 57, 2, 62, 15, 29], ⟨17, true, (125459/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [42, 55, 57, 61, 12, 10, 27], ⟨237, true, (1867/8000)⟩⟩, ⟨.polynomial 70, [15, 1, 64], ⟨14, true, (372649/1000000)⟩⟩, ⟨.polynomial 49, [3, 79, 62], ⟨18, true, (319/800)⟩⟩, ⟨.polynomial 68, [10, 80, 59], ⟨78, true, (349467/1000000)⟩⟩, ⟨.polynomial 71, [14, 78, 9], ⟨234, true, (320139/1000000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (320139/1000000)⟩, ⟨78, true, (349467/1000000)⟩, ⟨18, true, (319/800)⟩, ⟨14, true, (372649/1000000)⟩, ⟨237, true, (1867/8000)⟩, ⟨17, true, (125459/1000000)⟩, ⟨16, true, (851/4000)⟩, ⟨26, true, (27529/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 51, [4, 78, 71], ⟨239, true, (671/1600)⟩⟩, ⟨.polynomial 54, [76, 75, 14], ⟨357, true, (10237/31250)⟩⟩, ⟨.polynomial 55, [77, 74, 13], ⟨359, true, (24337/62500)⟩⟩, ⟨.polynomial 69, [71, 17, 69], ⟨146, true, (328177/1000000)⟩⟩, ⟨.polynomial 58, [72, 12, 67], ⟨148, true, (7823/20000)⟩⟩, ⟨.polynomial 76, [29, 18, 71], ⟨156, true, (331803/1000000)⟩⟩, ⟨.polynomial 73, [9, 69, 8, 74, 58], ⟨17, true, (31399/250000)⟩⟩, ⟨.polynomial 74, [93, 78, 91, 6, 53, 4, 66], ⟨257, true, (122249/1000000)⟩⟩]
def state37 : List Endpoint := [⟨257, true, (122249/1000000)⟩, ⟨17, true, (31399/250000)⟩, ⟨156, true, (331803/1000000)⟩, ⟨148, true, (7823/20000)⟩, ⟨146, true, (328177/1000000)⟩, ⟨359, true, (24337/62500)⟩, ⟨357, true, (10237/31250)⟩, ⟨239, true, (671/1600)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 23, [95, 51, 87, 89, 15, 26, 62], ⟨46, true, (122239/1000000)⟩⟩, ⟨.polynomial 75, [28, 2, 77], ⟨14, true, (186393/500000)⟩⟩, ⟨.polynomial 66, [94, 3, 34], ⟨15, true, (63163/200000)⟩⟩, ⟨.polynomial 43, [12, 69], ⟨47, true, (7717/50000)⟩⟩, ⟨.polynomial 44, [7, 63], ⟨489, true, (9339/50000)⟩⟩, ⟨.polynomial 45, [13], ⟨123, true, (320139/1000000)⟩⟩, ⟨.polynomial 46, [3], ⟨13, true, (63163/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [73, 24, 97, 6, 103, 15, 95], ⟨236, true, (129981/1000000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (129981/1000000)⟩, ⟨13, true, (63163/200000)⟩, ⟨123, true, (320139/1000000)⟩, ⟨489, true, (9339/50000)⟩, ⟨47, true, (7717/50000)⟩, ⟨15, true, (63163/200000)⟩, ⟨14, true, (186393/500000)⟩, ⟨46, true, (122239/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨236, true, (129981/1000000)⟩, ⟨13, true, (63163/200000)⟩, ⟨123, true, (320139/1000000)⟩, ⟨489, true, (9339/50000)⟩, ⟨47, true, (7717/50000)⟩, ⟨14, true, (186393/500000)⟩, ⟨46, true, (122239/1000000)⟩, ⟨257, true, (122249/1000000)⟩, ⟨17, true, (31399/250000)⟩, ⟨156, true, (331803/1000000)⟩, ⟨148, true, (7823/20000)⟩, ⟨146, true, (328177/1000000)⟩, ⟨359, true, (24337/62500)⟩, ⟨357, true, (10237/31250)⟩, ⟨239, true, (671/1600)⟩, ⟨78, true, (349467/1000000)⟩, ⟨18, true, (319/800)⟩, ⟨26, true, (27529/250000)⟩, ⟨468, true, (2497/20000)⟩, ⟨346, true, (97163/1000000)⟩, ⟨157, true, (97219/1000000)⟩, ⟨136, true, (73959/500000)⟩, ⟨139, true, (353361/1000000)⟩, ⟨137, true, (167361/1000000)⟩, ⟨456, true, (21909/200000)⟩, ⟨457, true, (108841/1000000)⟩, ⟨189, true, (77583/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨378, false, (98693/200000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨148, false, (286740159/502000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 23, 25, 26, 40, 42, 45, 52, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 20, 8, 66, 6, 24, 11], ⟨467, true, (71111/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 20, 62, 1, 8, 14, 26], ⟨567, true, (70819/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [40, 20, 30, 63, 32, 6, 17], ⟨67, true, (81779/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [39, 14, 24, 22, 15, 55, 53], ⟨569, true, (8159/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [37, 13, 25, 62, 63, 57, 14], ⟨468, true, (24997/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 25, 28, 18, 64, 58, 15], ⟨478, true, (41133/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [35, 50, 62, 63, 7, 14, 22], ⟨16, true, (53231/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [42, 53, 1, 58, 12, 23], ⟨17, true, (62809/500000)⟩⟩]
def state39 : List Endpoint := [⟨17, true, (62809/500000)⟩, ⟨16, true, (53231/250000)⟩, ⟨478, true, (41133/200000)⟩, ⟨468, true, (24997/200000)⟩, ⟨569, true, (8159/40000)⟩, ⟨67, true, (81779/500000)⟩, ⟨567, true, (70819/500000)⟩, ⟨467, true, (71111/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [39, 51, 53, 57, 10, 8, 22], ⟨237, true, (233481/1000000)⟩⟩, ⟨.polynomial 70, [13, 1, 60], ⟨14, true, (186479/500000)⟩⟩, ⟨.polynomial 49, [3, 74, 58], ⟨18, true, (99731/250000)⟩⟩, ⟨.polynomial 68, [8, 75, 55], ⟨78, true, (174779/500000)⟩⟩, ⟨.polynomial 71, [12, 73, 31], ⟨234, true, (20009/62500)⟩⟩, ⟨.polynomial 51, [4, 73, 67], ⟨239, true, (419481/1000000)⟩⟩, ⟨.polynomial 54, [72, 71, 12], ⟨357, true, (163819/500000)⟩⟩, ⟨.polynomial 55, [73, 70, 11], ⟨359, true, (15599/40000)⟩⟩]
def state40 : List Endpoint := [⟨359, true, (15599/40000)⟩, ⟨357, true, (163819/500000)⟩, ⟨239, true, (419481/1000000)⟩, ⟨234, true, (20009/62500)⟩, ⟨78, true, (174779/500000)⟩, ⟨18, true, (99731/250000)⟩, ⟨14, true, (186479/500000)⟩, ⟨237, true, (233481/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 69, [67, 15, 65], ⟨146, true, (164111/500000)⟩⟩, ⟨.polynomial 58, [68, 11, 63], ⟨148, true, (78333/200000)⟩⟩, ⟨.polynomial 76, [38, 16, 67], ⟨156, true, (331857/1000000)⟩⟩, ⟨.polynomial 73, [9, 65, 8, 70, 54], ⟨17, true, (5027/40000)⟩⟩, ⟨.polynomial 74, [88, 74, 86, 6, 50, 4, 62], ⟨257, true, (122341/1000000)⟩⟩, ⟨.polynomial 23, [90, 48, 82, 84, 38, 24, 58], ⟨46, true, (24463/200000)⟩⟩, ⟨.polynomial 43, [10, 63], ⟨47, true, (154381/1000000)⟩⟩, ⟨.polynomial 45, [10], ⟨123, true, (20009/62500)⟩⟩]
def state41 : List Endpoint := [⟨123, true, (20009/62500)⟩, ⟨47, true, (154381/1000000)⟩, ⟨46, true, (24463/200000)⟩, ⟨257, true, (122341/1000000)⟩, ⟨17, true, (5027/40000)⟩, ⟨156, true, (331857/1000000)⟩, ⟨148, true, (78333/200000)⟩, ⟨146, true, (164111/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨123, true, (20009/62500)⟩, ⟨47, true, (154381/1000000)⟩, ⟨46, true, (24463/200000)⟩, ⟨257, true, (122341/1000000)⟩, ⟨17, true, (5027/40000)⟩, ⟨156, true, (331857/1000000)⟩, ⟨148, true, (78333/200000)⟩, ⟨146, true, (164111/500000)⟩, ⟨359, true, (15599/40000)⟩, ⟨357, true, (163819/500000)⟩, ⟨239, true, (419481/1000000)⟩, ⟨234, true, (20009/62500)⟩, ⟨78, true, (174779/500000)⟩, ⟨468, true, (24997/200000)⟩, ⟨26, true, (27529/250000)⟩, ⟨346, true, (97163/1000000)⟩, ⟨157, true, (97219/1000000)⟩, ⟨136, true, (73959/500000)⟩, ⟨139, true, (353361/1000000)⟩, ⟨137, true, (167361/1000000)⟩, ⟨456, true, (21909/200000)⟩, ⟨457, true, (108841/1000000)⟩, ⟨189, true, (77583/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨234, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [35, 13, 56, 2, 62, 11, 54], ⟨236, true, (64991/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 17, 5, 59, 3, 21, 8], ⟨467, true, (889/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 17, 55, 1, 5, 11, 23], ⟨567, true, (141659/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 16, 27, 56, 28, 4, 15], ⟨67, true, (163583/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [34, 11, 21, 19, 12, 49, 47], ⟨569, true, (12763/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [33, 10, 22, 55, 56, 51, 11], ⟨468, true, (1563/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 22, 25, 15, 57, 52, 12], ⟨478, true, (102939/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [33, 44, 46, 49, 7, 6, 17], ⟨237, true, (46701/200000)⟩⟩]
def state42 : List Endpoint := [⟨237, true, (46701/200000)⟩, ⟨478, true, (102939/500000)⟩, ⟨468, true, (1563/12500)⟩, ⟨569, true, (12763/62500)⟩, ⟨67, true, (163583/1000000)⟩, ⟨567, true, (141659/1000000)⟩, ⟨467, true, (889/6250)⟩, ⟨236, true, (64991/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 68, [4, 64, 46], ⟨78, true, (349583/1000000)⟩⟩, ⟨.polynomial 71, [8, 62, 24], ⟨234, true, (64029/200000)⟩⟩, ⟨.polynomial 51, [2, 62, 57], ⟨239, true, (83901/200000)⟩⟩, ⟨.polynomial 54, [61, 60, 8], ⟨357, true, (327659/1000000)⟩⟩, ⟨.polynomial 55, [62, 60, 7], ⟨359, true, (6097/15625)⟩⟩, ⟨.polynomial 69, [57, 11, 55], ⟨146, true, (4103/12500)⟩⟩, ⟨.polynomial 58, [58, 7, 54], ⟨148, true, (195939/500000)⟩⟩, ⟨.polynomial 76, [31, 12, 57], ⟨156, true, (165939/500000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (165939/500000)⟩, ⟨148, true, (195939/500000)⟩, ⟨146, true, (4103/12500)⟩, ⟨359, true, (6097/15625)⟩, ⟨357, true, (327659/1000000)⟩, ⟨239, true, (83901/200000)⟩, ⟨234, true, (64029/200000)⟩, ⟨78, true, (349583/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 74, [76, 63, 74, 5, 41, 3, 52], ⟨257, true, (15297/125000)⟩⟩, ⟨.polynomial 43, [8, 52], ⟨47, true, (19299/125000)⟩⟩, ⟨.polynomial 45, [8], ⟨123, true, (64029/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 34, 72, 18, 2, 7, 40], ⟨567, true, (141667/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 14, 44, 73, 45, 2, 11], ⟨67, true, (16359/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [51, 7, 38, 36, 8, 66, 64], ⟨569, true, (102151/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [50, 6, 39, 72, 73, 68, 7], ⟨468, true, (125063/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 39, 42, 11, 74, 69, 8], ⟨478, true, (102983/500000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (102983/500000)⟩, ⟨468, true, (125063/1000000)⟩, ⟨569, true, (102151/500000)⟩, ⟨67, true, (16359/100000)⟩, ⟨567, true, (141667/1000000)⟩, ⟨123, true, (64029/200000)⟩, ⟨47, true, (19299/125000)⟩, ⟨257, true, (15297/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨478, true, (102983/500000)⟩, ⟨468, true, (125063/1000000)⟩, ⟨569, true, (102151/500000)⟩, ⟨67, true, (16359/100000)⟩, ⟨567, true, (141667/1000000)⟩, ⟨123, true, (64029/200000)⟩, ⟨239, true, (83901/200000)⟩, ⟨236, true, (64991/500000)⟩, ⟨26, true, (27529/250000)⟩, ⟨346, true, (97163/1000000)⟩, ⟨157, true, (97219/1000000)⟩, ⟨136, true, (73959/500000)⟩, ⟨139, true, (353361/1000000)⟩, ⟨137, true, (167361/1000000)⟩, ⟨457, true, (108841/1000000)⟩, ⟨189, true, (77583/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨27, true, (22243/200000)⟩, ⟨169, false, (4309/10000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨189, false, (67348039329919239/126002000000000000)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (3154141749/6300100000)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (286740159/502000000)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 13, 23, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [19, 28, 30, 33, 5, 7, 6], ⟨237, true, (233511/1000000)⟩⟩, ⟨.polynomial 68, [4, 45, 30], ⟨78, true, (34959/100000)⟩⟩, ⟨.polynomial 51, [1, 43, 38], ⟨239, true, (419511/1000000)⟩⟩, ⟨.polynomial 54, [42, 41, 7], ⟨357, true, (327667/1000000)⟩⟩, ⟨.polynomial 55, [43, 41, 6], ⟨359, true, (195151/500000)⟩⟩, ⟨.polynomial 58, [39, 5, 36], ⟨148, true, (195983/500000)⟩⟩, ⟨.polynomial 76, [16, 10, 39], ⟨156, true, (165943/500000)⟩⟩, ⟨.polynomial 74, [55, 43, 53, 4, 25, 2, 34], ⟨257, true, (12239/100000)⟩⟩]
def state45 : List Endpoint := [⟨257, true, (12239/100000)⟩, ⟨156, true, (165943/500000)⟩, ⟨148, true, (195983/500000)⟩, ⟨359, true, (195151/500000)⟩, ⟨357, true, (327667/1000000)⟩, ⟨239, true, (419511/1000000)⟩, ⟨78, true, (34959/100000)⟩, ⟨237, true, (233511/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 43, [6, 34], ⟨47, true, (30879/200000)⟩⟩, ⟨.polynomial 44, [3, 31], ⟨489, true, (18717/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 19, 52, 17, 2, 6, 24], ⟨567, true, (14167/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 12, 28, 53, 29, 2, 9], ⟨67, true, (20449/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [33, 5, 23, 51, 52, 47, 6], ⟨468, true, (7817/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 23, 26, 9, 53, 48, 7], ⟨478, true, (103001/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [33, 42, 44, 47, 19, 21, 11], ⟨237, true, (29189/125000)⟩⟩, ⟨.polynomial 68, [3, 59, 44], ⟨78, true, (43699/125000)⟩⟩]
def state46 : List Endpoint := [⟨78, true, (43699/125000)⟩, ⟨237, true, (29189/125000)⟩, ⟨478, true, (103001/500000)⟩, ⟨468, true, (7817/62500)⟩, ⟨67, true, (20449/125000)⟩, ⟨567, true, (14167/100000)⟩, ⟨489, true, (18717/100000)⟩, ⟨47, true, (30879/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨78, true, (43699/125000)⟩, ⟨237, true, (29189/125000)⟩, ⟨478, true, (103001/500000)⟩, ⟨468, true, (7817/62500)⟩, ⟨567, true, (14167/100000)⟩, ⟨489, true, (18717/100000)⟩, ⟨26, true, (27529/250000)⟩, ⟨157, true, (97219/1000000)⟩, ⟨136, true, (73959/500000)⟩, ⟨139, true, (353361/1000000)⟩, ⟨189, true, (77583/250000)⟩, ⟨689, true, (63337/500000)⟩, ⟨268, true, (46939/500000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (866897/1000000)⟩, ⟨289, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 5, 6, 24, 26, 27, 28, 31, 32, 33, 36, 37, 39, 47, 48, 49, 50, 51, 52, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 51, [1, 24, 21], ⟨239, true, (52439/125000)⟩⟩, ⟨.polynomial 77, [26, 13, 4], ⟨248, true, (6239/20000)⟩⟩, ⟨.polynomial 58, [21, 4, 18], ⟨148, true, (196001/500000)⟩⟩, ⟨.polynomial 76, [10, 7, 21], ⟨156, true, (331889/1000000)⟩⟩, ⟨.polynomial 23, [34, 15, 29, 30, 10, 9, 19], ⟨46, true, (30591/250000)⟩⟩, ⟨.polynomial 25, [0, 32, 8], ⟨48, true, (85109/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [20, 2, 14, 28, 29, 26, 3], ⟨468, true, (31269/250000)⟩⟩]
def state47 : List Endpoint := [⟨468, true, (31269/250000)⟩, ⟨48, true, (85109/250000)⟩, ⟨46, true, (30591/250000)⟩, ⟨156, true, (331889/1000000)⟩, ⟨148, true, (196001/500000)⟩, ⟨248, true, (6239/20000)⟩, ⟨239, true, (52439/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-85109/250000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-52439/125000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-6239/20000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-196001/500000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-77583/250000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-31269/250000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-43699/125000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation26
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor31 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-353361/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (85109/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((85109/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (52439/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((52439/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (6239/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((6239/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (196001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((196001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (77583/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((77583/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (31269/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((31269/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (43699/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((43699/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (353361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((353361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((67177/500000),(306309/1000000)), ((132421/1000000),(375387/1000000)), ((85189/125000),(82051/100000)), ((85189/125000),(82051/100000)), ((85189/125000),(82051/100000)), ((85189/125000),(167331/200000)), ((292549/500000),(728873/1000000)), ((32481/100000),(466141/1000000)), ((223641/1000000),(213971/500000)), ((302711/500000),(370367/500000)), ((910833/1000000),1), ((153259841/502000000),(86913/200000)), ((132421/1000000),(76729191/251000000)), ((907827/1000000),1)]

def box0 : Box := [((31/251),(306309/1000000)), ((31/251),(90773/200000)), ((543017/1000000),(13081/15625)), ((132241/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((451999/1000000),(156699/200000)), ((43301/200000),(3399/6250)), ((43301/200000),(65673/125000)), ((452191/1000000),(156699/200000)), ((163501/200000),1), ((153259841/502000000),(487091/1000000)), ((31/251),(76729191/251000000)), ((419979/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(322867/500000)⟩, ⟨1,0,false,(306309/1000000)⟩, ⟨1,13,true,(419979/500000)⟩, ⟨2,1,false,(456983/1000000)⟩, ⟨2,2,true,(543017/1000000)⟩, ⟨3,1,false,(90773/200000)⟩, ⟨3,3,true,(132241/200000)⟩, ⟨4,2,false,(13081/15625)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(306309/1000000)), ((31/251),(90773/200000)), ((543017/1000000),(13081/15625)), ((132241/200000),(220/251)), ((620633/1000000),(220/251)), ((107207/200000),(858901/1000000)), ((264143/500000),(765563/1000000)), ((74669/250000),(3399/6250)), ((43301/200000),(65673/125000)), ((452191/1000000),(155029/200000)), ((163501/200000),1), ((153259841/502000000),(484493/1000000)), ((31/251),(76729191/251000000)), ((419979/500000),1)]
def cutGroup1 : List Cut := [⟨5,4,true,(620633/1000000)⟩, ⟨6,11,false,(484493/1000000)⟩, ⟨7,5,false,(858901/1000000)⟩, ⟨8,6,false,(195257/250000)⟩, ⟨9,9,false,(155029/200000)⟩, ⟨10,7,true,(74669/250000)⟩, ⟨11,6,true,(264143/500000)⟩, ⟨12,6,false,(765563/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((13031/100000),(306309/1000000)), ((31/251),(90773/200000)), ((620633/1000000),(13081/15625)), ((132241/200000),(858901/1000000)), ((620633/1000000),(13081/15625)), ((132241/200000),(858901/1000000)), ((264143/500000),(765563/1000000)), ((74669/250000),(3399/6250)), ((43301/200000),(471819/1000000)), ((516627/1000000),(155029/200000)), ((163501/200000),1), ((153259841/502000000),(484493/1000000)), ((31/251),(76729191/251000000)), ((419979/500000),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(64057/125000)⟩, ⟨14,8,false,(471819/1000000)⟩, ⟨15,9,true,(516627/1000000)⟩, ⟨16,3,false,(858901/1000000)⟩, ⟨16,5,true,(132241/200000)⟩, ⟨17,2,true,(620633/1000000)⟩, ⟨17,4,false,(13081/15625)⟩, ⟨18,0,true,(13031/100000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((13031/100000),(306309/1000000)), ((127643/1000000),(398701/1000000)), ((620633/1000000),(83201/100000)), ((132241/200000),(83201/100000)), ((132241/200000),(83201/100000)), ((132241/200000),(858901/1000000)), ((264143/500000),(765563/1000000)), ((74669/250000),(255833/500000)), ((43301/200000),(471819/1000000)), ((516627/1000000),(155029/200000)), ((163501/200000),1), ((153259841/502000000),(484493/1000000)), ((127643/1000000),(76729191/251000000)), ((419979/500000),1)]
def cutGroup3 : List Cut := [⟨19,2,false,(83201/100000)⟩, ⟨20,4,false,(83201/100000)⟩, ⟨21,12,true,(127643/1000000)⟩, ⟨22,1,true,(127643/1000000)⟩, ⟨23,3,false,(83201/100000)⟩, ⟨23,4,true,(132241/200000)⟩, ⟨24,1,false,(398701/1000000)⟩, ⟨25,7,false,(255833/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((132033/1000000),(306309/1000000)), ((63973/500000),(398701/1000000)), ((132241/200000),(83201/100000)), ((663017/1000000),(83201/100000)), ((132241/200000),(83201/100000)), ((132241/200000),(858901/1000000)), ((264143/500000),(765563/1000000)), ((74669/250000),(255833/500000)), ((43301/200000),(471819/1000000)), ((516627/1000000),(155029/200000)), ((825049/1000000),1), ((153259841/502000000),(118573/250000)), ((63973/500000),(76729191/251000000)), ((848149/1000000),1)]
def cutGroup4 : List Cut := [⟨26,2,true,(132241/200000)⟩, ⟨27,0,true,(132033/1000000)⟩, ⟨28,1,true,(63973/500000)⟩, ⟨1,10,true,(825049/1000000)⟩, ⟨1,13,true,(848149/1000000)⟩, ⟨29,12,true,(63973/500000)⟩, ⟨3,3,true,(663017/1000000)⟩, ⟨3,11,false,(118573/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((132033/1000000),(306309/1000000)), ((63973/500000),(398701/1000000)), ((132241/200000),(823433/1000000)), ((169701/250000),(83201/100000)), ((132241/200000),(83201/100000)), ((132241/200000),(429287/500000)), ((264143/500000),(152507/200000)), ((74669/250000),(255833/500000)), ((43301/200000),(471819/1000000)), ((516627/1000000),(155029/200000)), ((8973/10000),1), ((153259841/502000000),(44277/100000)), ((63973/500000),(76729191/251000000)), ((440877/500000),1)]
def cutGroup5 : List Cut := [⟨4,2,false,(823433/1000000)⟩, ⟨4,10,true,(8973/10000)⟩, ⟨6,3,true,(169701/250000)⟩, ⟨6,11,false,(44277/100000)⟩, ⟨7,13,true,(431369/500000)⟩, ⟨8,6,false,(152507/200000)⟩, ⟨30,5,false,(429287/500000)⟩, ⟨30,13,true,(440877/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((132033/1000000),(306309/1000000)), ((63973/500000),(398701/1000000)), ((132241/200000),(823433/1000000)), ((169701/250000),(83201/100000)), ((132241/200000),(83201/100000)), ((132241/200000),(429287/500000)), ((22861/40000),(91839/125000)), ((158283/500000),(99761/200000)), ((110473/500000),(461257/1000000)), ((519907/1000000),(759823/1000000)), ((8973/10000),1), ((153259841/502000000),(44277/100000)), ((63973/500000),(76729191/251000000)), ((440877/500000),1)]
def cutGroup6 : List Cut := [⟨9,9,false,(759823/1000000)⟩, ⟨10,7,true,(158283/500000)⟩, ⟨11,6,true,(22861/40000)⟩, ⟨11,7,false,(99761/200000)⟩, ⟨31,8,true,(110473/500000)⟩, ⟨12,6,false,(91839/125000)⟩, ⟨13,9,true,(519907/1000000)⟩, ⟨14,8,false,(461257/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((133719/1000000),(306309/1000000)), ((128301/1000000),(398701/1000000)), ((132241/200000),(823433/1000000)), ((169701/250000),(823433/1000000)), ((169701/250000),(823433/1000000)), ((169701/250000),(429287/500000)), ((22861/40000),(91839/125000)), ((158283/500000),(99761/200000)), ((110473/500000),(461257/1000000)), ((116379/200000),(759823/1000000)), ((8973/10000),1), ((153259841/502000000),(44277/100000)), ((128301/1000000),(76729191/251000000)), ((440877/500000),1)]
def cutGroup7 : List Cut := [⟨15,9,true,(116379/200000)⟩, ⟨16,5,true,(169701/250000)⟩, ⟨17,4,false,(823433/1000000)⟩, ⟨18,0,true,(133719/1000000)⟩, ⟨21,12,true,(128301/1000000)⟩, ⟨22,1,true,(128301/1000000)⟩, ⟨23,3,false,(823433/1000000)⟩, ⟨23,4,true,(169701/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((133787/1000000),(306309/1000000)), ((128313/1000000),(194629/500000)), ((169701/250000),(82051/100000)), ((169701/250000),(823433/1000000)), ((169701/250000),(823433/1000000)), ((169701/250000),(429287/500000)), ((22861/40000),(91839/125000)), ((158283/500000),(97651/200000)), ((110473/500000),(461257/1000000)), ((116379/200000),(759823/1000000)), ((910833/1000000),1), ((153259841/502000000),(44277/100000)), ((128313/1000000),(76729191/251000000)), ((440877/500000),1)]
def cutGroup8 : List Cut := [⟨24,1,false,(194629/500000)⟩, ⟨25,7,false,(97651/200000)⟩, ⟨26,2,true,(169701/250000)⟩, ⟨27,0,true,(133787/1000000)⟩, ⟨28,1,true,(128313/1000000)⟩, ⟨29,12,true,(128313/1000000)⟩, ⟨4,2,false,(82051/100000)⟩, ⟨4,10,true,(910833/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((133787/1000000),(306309/1000000)), ((128313/1000000),(375387/1000000)), ((169701/250000),(82051/100000)), ((85189/125000),(823433/1000000)), ((169701/250000),(823433/1000000)), ((169701/250000),(167331/200000)), ((22861/40000),(91839/125000)), ((32481/100000),(97651/200000)), ((110473/500000),(461257/1000000)), ((116379/200000),(370367/500000)), ((910833/1000000),1), ((153259841/502000000),(86913/200000)), ((26463/200000),(76729191/251000000)), ((907827/1000000),1)]
def cutGroup9 : List Cut := [⟨32,12,true,(26463/200000)⟩, ⟨6,3,true,(85189/125000)⟩, ⟨6,11,false,(86913/200000)⟩, ⟨30,5,false,(167331/200000)⟩, ⟨30,13,true,(907827/1000000)⟩, ⟨9,9,false,(370367/500000)⟩, ⟨10,7,true,(32481/100000)⟩, ⟨11,1,false,(375387/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((133787/1000000),(306309/1000000)), ((128313/1000000),(375387/1000000)), ((169701/250000),(82051/100000)), ((85189/125000),(823433/1000000)), ((169701/250000),(82051/100000)), ((85189/125000),(167331/200000)), ((292549/500000),(728873/1000000)), ((32481/100000),(466141/1000000)), ((223641/1000000),(213971/500000)), ((302711/500000),(370367/500000)), ((910833/1000000),1), ((153259841/502000000),(86913/200000)), ((26463/200000),(76729191/251000000)), ((907827/1000000),1)]
def cutGroup10 : List Cut := [⟨11,6,true,(292549/500000)⟩, ⟨11,7,false,(466141/1000000)⟩, ⟨31,8,true,(223641/1000000)⟩, ⟨12,6,false,(728873/1000000)⟩, ⟨14,8,false,(213971/500000)⟩, ⟨15,9,true,(302711/500000)⟩, ⟨16,5,true,(85189/125000)⟩, ⟨17,4,false,(82051/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨18,0,true,(67177/500000)⟩, ⟨21,12,true,(132421/1000000)⟩, ⟨22,1,true,(132421/1000000)⟩, ⟨23,3,false,(82051/100000)⟩, ⟨23,4,true,(85189/125000)⟩, ⟨26,2,true,(85189/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact coordinate_bounds p hbox hs hstate47


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,7) false, Bracket.fact (3,9,7) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-95914718397/500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10894093997/40000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-39532397829/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19018727903463/62750000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-217555861977/1000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-70693369407/250000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-2220919657/1000000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-18455385701/500000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-132425007251/500000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-25077124671/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((318058083/50000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-53467592097507/251000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-301332224637/1000000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-25357/100000))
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
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((1711684740061/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,6,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-26467132631697/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,6,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-19521385683/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,7,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-44940707358579/502000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-25354061417/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,7,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((39178518241173/502000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (1,6,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (3,9,7) true) :: tb20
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

def seeds : List Endpoint := [⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨169, false, (42817959599053/125500000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨125, false, (149560276713/200000000000)⟩, ⟨248, false, (224387317540641/502000000000000)⟩, ⟨239, false, (688089/1000000)⟩, ⟨235, false, (688089/1000000)⟩, ⟨234, false, (56458390539/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨78, false, (1136299607497/2000000000000)⟩, ⟨18, false, (702301/1000000)⟩, ⟨16, false, (511888236773/1000000000000)⟩, ⟨48, false, (258636179/502000000)⟩, ⟨14, false, (702301/1000000)⟩, ⟨39, false, (94293472396037/125500000000000)⟩, ⟨35, false, (82051/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (48128512165617/251000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (84561835293/200000000000)⟩, ⟨156, true, (41640576597/125000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (5849884233/50000000000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (78326224371831/251000000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (11425957493/31250000000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨128, true, (240718014858171/502000000000000)⟩, ⟨249, true, (154248829648053/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨238, true, (375333350609/4016000000000)⟩, ⟨237, true, (741339239/4000000000)⟩, ⟨236, true, (79545969/800000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (19018727903463/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (109765262447/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (375203/1000000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨38, true, (5995756898193/25100000000000)⟩, ⟨37, true, (10894093997/40000000000)⟩, ⟨36, true, (95914718397/500000000000)⟩, ⟨13, true, (31963168367/125000000000)⟩, ⟨35, true, (85189/125000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨26, true, (25957657667/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (54621137300510953/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((54621137300510953/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (42817959599053/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((42817959599053/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (31484182424333/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((31484182424333/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (25935885880993/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((25935885880993/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (14735479278209/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((14735479278209/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (82051/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((82051/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (20641299719/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((20641299719/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (867579/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((867579/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (78340984011/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((78340984011/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (149560276713/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((149560276713/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (224387317540641/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((224387317540641/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (688089/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((688089/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (688089/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((688089/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (56458390539/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((56458390539/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (423190698694007/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((423190698694007/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (1136299607497/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((1136299607497/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (702301/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((702301/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (511888236773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((511888236773/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (258636179/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((258636179/502000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (702301/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((702301/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (94293472396037/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((94293472396037/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (82051/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((82051/100000))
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
    floor_seed hs (5,6,9) false (48128512165617/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-48128512165617/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (84561835293/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-84561835293/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (41640576597/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-41640576597/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (5849884233/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-5849884233/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (4358700281/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-4358700281/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,8) false (78326224371831/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-78326224371831/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (64481794350029/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-64481794350029/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (11425957493/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-11425957493/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (17949/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-17949/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (240718014858171/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-240718014858171/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (154248829648053/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-154248829648053/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (85189/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-85189/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (25938512727/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-25938512727/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,8) true (375333350609/4016000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 false
              [(-1,[2, 11]), (1,[1, 11])] ((-375333350609/4016000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,7) true (741339239/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-741339239/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,6) true (79545969/800000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 6 false
              [(-1,[2, 7]), (1,[1, 7])] ((-79545969/800000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (19018727903463/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19018727903463/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (109765262447/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-109765262447/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (375203/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-375203/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (27178393749/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-27178393749/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (5995756898193/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-5995756898193/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (10894093997/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10894093997/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (95914718397/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-95914718397/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (31963168367/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-31963168367/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (85189/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-85189/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (120215359167/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-120215359167/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (72795369860757/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-72795369860757/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,6) true (25957657667/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 false
              [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6])] ((-25957657667/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (103096786107/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-103096786107/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (103404604759/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-103404604759/500000000000))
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
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(-1,[13, 369]), (-1,[36, 139]), (1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(1,[137, 789]), (-1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 2 4 1 7 8
def clause : Clause := [[(-1,[147, 28]), (-1,[178, 24]), (-1,[478, 12]), (1,[148, 27])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 8 2 3 4 6
def clause : Clause := [[(-1,[234, 68]), (-1,[346, 28]), (-1,[246, 38]), (1,[236, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 0 3 5 6
def clause : Clause := [[(-1,[35, 246]), (-1,[356, 24]), (1,[56, 234]), (-1,[36, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (1,[69, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (1,[569, 234]), (-1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (-1,[57, 124]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 2 4 6
def clause : Clause := [[(-1,[24, 356]), (-1,[246, 35]), (1,[46, 235]), (-1,[26, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (1,[257, 14]), (-1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 3 4 6 8
def clause : Clause := [[(-1,[346, 178]), (1,[468, 137]), (-1,[368, 147]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (0,7,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,5,7,8⟩
def clause : Clause := [[(-1,[345, 378]), (1,[347, 358]), (-1,[348, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (-1,[457, 18]), (-1,[57, 148]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.supportPent (1,9,5,4,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (1,[236, 357]), (-1,[237, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (1,[689, 357]), (-1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (1,[46, 128]), (-1,[26, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,4,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,8) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C79.terms (by simpa [C79.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [70, 68, 27], ⟨18, true, (40553/100000)⟩⟩, ⟨.polynomial 1, [65, 60, 53], ⟨234, true, (35679/125000)⟩⟩, ⟨.polynomial 2, [65, 58, 42], ⟨239, true, (185667/500000)⟩⟩, ⟨.polynomial 3, [50, 45, 32], ⟨359, true, (377747/1000000)⟩⟩, ⟨.polynomial 4, [8, 44, 28], ⟨137, false, (283657/1000000)⟩⟩, ⟨.polynomial 5, [8, 38, 30], ⟨478, false, (82663/250000)⟩⟩, ⟨.polynomial 6, [6, 31, 30], ⟨789, false, (49499/200000)⟩⟩, ⟨.polynomial 7, [84, 49, 83, 52, 27], ⟨136, true, (102883/1000000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (102883/1000000)⟩, ⟨789, false, (49499/200000)⟩, ⟨478, false, (82663/250000)⟩, ⟨137, false, (283657/1000000)⟩, ⟨359, true, (377747/1000000)⟩, ⟨239, true, (185667/500000)⟩, ⟨234, true, (35679/125000)⟩, ⟨18, true, (40553/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 0, 61, 55, 13], ⟨346, true, (50583/500000)⟩⟩, ⟨.polynomial 9, [63, 55, 59, 57, 15], ⟨358, true, (146009/1000000)⟩⟩, ⟨.polynomial 10, [82, 35, 9, 43, 13], ⟨17, true, (17567/125000)⟩⟩, ⟨.polynomial 11, [71, 36, 68, 44, 14], ⟨127, true, (208991/1000000)⟩⟩, ⟨.polynomial 12, [65, 37, 58, 45, 7], ⟨148, true, (164923/500000)⟩⟩, ⟨.polynomial 13, [51, 38, 46, 44, 16], ⟨157, true, (107491/1000000)⟩⟩, ⟨.polynomial 14, [82, 40, 81, 41, 31], ⟨689, true, (105753/1000000)⟩⟩, ⟨.polynomial 15, [66, 40, 56, 48, 9], ⟨137, true, (18131/100000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (18131/100000)⟩, ⟨689, true, (105753/1000000)⟩, ⟨157, true, (107491/1000000)⟩, ⟨148, true, (164923/500000)⟩, ⟨127, true, (208991/1000000)⟩, ⟨17, true, (17567/125000)⟩, ⟨358, true, (146009/1000000)⟩, ⟨346, true, (50583/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [67, 41, 57, 49, 11], ⟨478, true, (211349/1000000)⟩⟩, ⟨.polynomial 16, [58, 41, 57, 42, 12], ⟨789, true, (30491/250000)⟩⟩, ⟨.polynomial 17, [98, 3, 86, 73, 32], ⟨268, true, (2961/31250)⟩⟩, ⟨.polynomial 18, [87, 1, 84, 42, 34], ⟨689, true, (33391/250000)⟩⟩, ⟨.polynomial 19, [78, 60, 76, 69, 31], ⟨479, true, (76251/500000)⟩⟩, ⟨.polynomial 20, [77, 60, 76, 61, 32], ⟨789, true, (131507/1000000)⟩⟩, ⟨.polynomial 21, [78, 2, 77, 44, 15], ⟨269, true, (310969/1000000)⟩⟩, ⟨.polynomial 22, [56, 103, 48, 107, 6, 105, 26], ⟨27, true, (101373/1000000)⟩⟩]
def state2 : List Endpoint := [⟨27, true, (101373/1000000)⟩, ⟨269, true, (310969/1000000)⟩, ⟨789, true, (131507/1000000)⟩, ⟨479, true, (76251/500000)⟩, ⟨689, true, (33391/250000)⟩, ⟨268, true, (2961/31250)⟩, ⟨789, true, (30491/250000)⟩, ⟨478, true, (211349/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [22, 92, 15, 104, 83, 98, 42], ⟨236, true, (24623/200000)⟩⟩, ⟨.polynomial 24, [51, 99, 67, 24, 70, 93, 39], ⟨136, true, (77287/500000)⟩⟩, ⟨.polynomial 25, [104, 85, 73, 110, 102, 87, 39], ⟨56, true, (117229/500000)⟩⟩, ⟨.polynomial 26, [54, 111, 95, 87, 26, 86, 37], ⟨16, true, (134599/500000)⟩⟩, ⟨.polynomial 27, [96, 86, 8, 112, 93, 87, 38], ⟨69, true, (6681/20000)⟩⟩, ⟨.polynomial 28, [76, 87, 71, 90, 25, 88, 42], ⟨569, true, (103089/500000)⟩⟩, ⟨.polynomial 29, [103, 18, 67, 112, 101, 90, 39], ⟨47, true, (87631/500000)⟩⟩, ⟨.polynomial 30, [115, 78, 90, 109, 112, 85, 43], ⟨46, true, (147147/1000000)⟩⟩]
def state3 : List Endpoint := [⟨46, true, (147147/1000000)⟩, ⟨47, true, (87631/500000)⟩, ⟨569, true, (103089/500000)⟩, ⟨69, true, (6681/20000)⟩, ⟨16, true, (134599/500000)⟩, ⟨56, true, (117229/500000)⟩, ⟨136, true, (77287/500000)⟩, ⟨236, true, (24623/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [66, 72, 60, 81, 65, 74, 36], ⟨467, true, (175403/1000000)⟩⟩, ⟨.polynomial 32, [66, 72, 58, 82, 20, 73, 37], ⟨478, true, (111151/500000)⟩⟩, ⟨.polynomial 33, [66, 74, 62, 30, 20, 76, 38], ⟨567, true, (162049/1000000)⟩⟩, ⟨.polynomial 34, [118, 68, 106, 95, 11, 73, 54], ⟨257, true, (142717/1000000)⟩⟩, ⟨.polynomial 35, [27, 61, 79, 69, 86, 64, 31], ⟨468, true, (1883/20000)⟩⟩, ⟨.polynomial 36, [59, 36, 103, 64, 8, 62, 37], ⟨67, true, (89309/500000)⟩⟩, ⟨.polynomial 37, [78, 95, 94, 84, 35, 63, 38], ⟨237, true, (49897/200000)⟩⟩, ⟨.polynomial 38, [61, 96, 95, 66, 16, 64, 39], ⟨267, true, (189539/1000000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (189539/1000000)⟩, ⟨237, true, (49897/200000)⟩, ⟨67, true, (89309/500000)⟩, ⟨468, true, (1883/20000)⟩, ⟨257, true, (142717/1000000)⟩, ⟨567, true, (162049/1000000)⟩, ⟨478, true, (111151/500000)⟩, ⟨467, true, (175403/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (189539/1000000)⟩, ⟨237, true, (49897/200000)⟩, ⟨67, true, (89309/500000)⟩, ⟨468, true, (1883/20000)⟩, ⟨257, true, (142717/1000000)⟩, ⟨567, true, (162049/1000000)⟩, ⟨478, true, (111151/500000)⟩, ⟨467, true, (175403/1000000)⟩, ⟨46, true, (147147/1000000)⟩, ⟨47, true, (87631/500000)⟩, ⟨569, true, (103089/500000)⟩, ⟨16, true, (134599/500000)⟩, ⟨56, true, (117229/500000)⟩, ⟨136, true, (77287/500000)⟩, ⟨236, true, (24623/200000)⟩, ⟨789, true, (131507/1000000)⟩, ⟨479, true, (76251/500000)⟩, ⟨689, true, (33391/250000)⟩, ⟨268, true, (2961/31250)⟩, ⟨137, true, (18131/100000)⟩, ⟨157, true, (107491/1000000)⟩, ⟨127, true, (208991/1000000)⟩, ⟨17, true, (17567/125000)⟩, ⟨358, true, (146009/1000000)⟩, ⟨346, true, (50583/500000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨169, false, (42817959599053/125500000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨248, false, (224387317540641/502000000000000)⟩, ⟨239, false, (688089/1000000)⟩, ⟨235, false, (688089/1000000)⟩, ⟨234, false, (56458390539/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨78, false, (1136299607497/2000000000000)⟩, ⟨18, false, (702301/1000000)⟩, ⟨48, false, (258636179/502000000)⟩, ⟨39, false, (94293472396037/125500000000000)⟩, ⟨35, false, (82051/100000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨238, true, (375333350609/4016000000000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨38, true, (5995756898193/25100000000000)⟩, ⟨37, true, (10894093997/40000000000)⟩, ⟨36, true, (95914718397/500000000000)⟩, ⟨35, true, (85189/125000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 24, 26, 28, 29, 30, 31, 34, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 73, 75, 76, 78, 80, 81, 82, 83, 84, 87, 88, 89, 90, 93, 94, 95, 96, 99, 100, 101, 102, 105, 106, 108, 109, 111, 113, 114, 115, 116, 118, 119, 120, 122, 123, 124, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [9, 22, 53], ⟨14, true, (204399/500000)⟩⟩, ⟨.polynomial 40, [9, 77, 4], ⟨48, true, (334297/1000000)⟩⟩, ⟨.polynomial 41, [13, 78, 52], ⟨18, true, (227599/500000)⟩⟩, ⟨.polynomial 42, [5, 79, 49], ⟨78, true, (182309/500000)⟩⟩, ⟨.polynomial 43, [6, 79, 49], ⟨69, true, (182309/500000)⟩⟩, ⟨.polynomial 44, [19, 75, 29], ⟨234, true, (317281/1000000)⟩⟩, ⟨.polynomial 45, [7, 75, 63], ⟨239, true, (87097/200000)⟩⟩, ⟨.polynomial 46, [7, 25, 53], ⟨278, true, (377291/1000000)⟩⟩]
def state5 : List Endpoint := [⟨278, true, (377291/1000000)⟩, ⟨239, true, (87097/200000)⟩, ⟨234, true, (317281/1000000)⟩, ⟨69, true, (182309/500000)⟩, ⟨78, true, (182309/500000)⟩, ⟨18, true, (227599/500000)⟩, ⟨48, true, (334297/1000000)⟩, ⟨14, true, (204399/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [8, 77, 53], ⟨269, true, (375539/1000000)⟩⟩, ⟨.polynomial 48, [41, 28, 62], ⟨347, false, (275671/500000)⟩⟩, ⟨.polynomial 49, [34, 71, 17], ⟨347, true, (369569/1000000)⟩⟩, ⟨.polynomial 50, [73, 72, 16], ⟨357, true, (348049/1000000)⟩⟩, ⟨.polynomial 51, [74, 71, 22], ⟨359, true, (196089/500000)⟩⟩, ⟨.polynomial 52, [26, 73, 63], ⟨138, true, (170287/500000)⟩⟩, ⟨.polynomial 53, [74, 73, 31], ⟨389, true, (79891/250000)⟩⟩, ⟨.polynomial 54, [68, 22, 66], ⟨146, true, (361403/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (361403/1000000)⟩, ⟨389, true, (79891/250000)⟩, ⟨138, true, (170287/500000)⟩, ⟨359, true, (196089/500000)⟩, ⟨357, true, (348049/1000000)⟩, ⟨347, true, (369569/1000000)⟩, ⟨347, false, (275671/500000)⟩, ⟨269, true, (375539/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [69, 22, 64], ⟨148, true, (204151/500000)⟩⟩, ⟨.polynomial 56, [37, 22, 68], ⟨156, true, (18127/50000)⟩⟩, ⟨.polynomial 57, [14, 60], ⟨47, true, (90493/500000)⟩⟩, ⟨.polynomial 58, [2, 45], ⟨489, true, (58821/250000)⟩⟩, ⟨.polynomial 59, [14], ⟨123, true, (317281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 83, 33, 103, 19, 86, 76], ⟨468, true, (120349/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [65, 79, 97, 103, 101, 89, 76], ⟨457, true, (25167/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [65, 1, 99, 31, 112, 17, 96], ⟨236, true, (26723/200000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (26723/200000)⟩, ⟨457, true, (25167/200000)⟩, ⟨468, true, (120349/1000000)⟩, ⟨123, true, (317281/1000000)⟩, ⟨489, true, (58821/250000)⟩, ⟨47, true, (90493/500000)⟩, ⟨156, true, (18127/50000)⟩, ⟨148, true, (204151/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [64, 70, 100, 26, 103, 1, 79], ⟨456, true, (127639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [65, 71, 101, 27, 99, 40], ⟨689, true, (67563/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [65, 0, 21, 102, 111, 94], ⟨268, true, (19961/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [65, 51, 97, 3, 31, 15, 4], ⟨567, true, (165463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [64, 85, 97, 29, 100, 95, 82], ⟨457, true, (127177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [65, 86, 98, 30, 97, 14], ⟨789, true, (13699/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [63, 0, 99, 22, 114, 104], ⟨79, true, (747/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [63, 15, 44, 55, 18, 85, 83], ⟨569, true, (44791/200000)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (44791/200000)⟩, ⟨79, true, (747/8000)⟩, ⟨789, true, (13699/100000)⟩, ⟨457, true, (127177/1000000)⟩, ⟨567, true, (165463/1000000)⟩, ⟨268, true, (19961/200000)⟩, ⟨689, true, (67563/500000)⟩, ⟨456, true, (127639/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, true, (44791/200000)⟩, ⟨79, true, (747/8000)⟩, ⟨457, true, (127177/1000000)⟩, ⟨567, true, (165463/1000000)⟩, ⟨268, true, (19961/200000)⟩, ⟨689, true, (67563/500000)⟩, ⟨456, true, (127639/1000000)⟩, ⟨236, true, (26723/200000)⟩, ⟨123, true, (317281/1000000)⟩, ⟨489, true, (58821/250000)⟩, ⟨47, true, (90493/500000)⟩, ⟨156, true, (18127/50000)⟩, ⟨148, true, (204151/500000)⟩, ⟨146, true, (361403/1000000)⟩, ⟨138, true, (170287/500000)⟩, ⟨357, true, (348049/1000000)⟩, ⟨347, true, (369569/1000000)⟩, ⟨347, false, (275671/500000)⟩, ⟨269, true, (375539/1000000)⟩, ⟨239, true, (87097/200000)⟩, ⟨18, true, (227599/500000)⟩, ⟨14, true, (204399/500000)⟩, ⟨67, true, (89309/500000)⟩, ⟨467, true, (175403/1000000)⟩, ⟨136, true, (77287/500000)⟩, ⟨479, true, (76251/500000)⟩, ⟨137, true, (18131/100000)⟩, ⟨127, true, (208991/1000000)⟩, ⟨358, true, (146009/1000000)⟩, ⟨346, true, (50583/500000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨169, false, (42817959599053/125500000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨248, false, (224387317540641/502000000000000)⟩, ⟨239, false, (688089/1000000)⟩, ⟨235, false, (688089/1000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨18, false, (702301/1000000)⟩, ⟨48, false, (258636179/502000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨238, true, (375333350609/4016000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨38, true, (5995756898193/25100000000000)⟩, ⟨35, true, (85189/125000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 29, 31, 34, 39, 45, 48, 51, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [37, 54, 26, 16, 68, 36], ⟨357, false, (254247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [38, 55, 27, 17, 65, 58], ⟨157, true, (116457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [19, 25, 64, 31, 10, 74, 29], ⟨126, true, (161573/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [39, 14, 27, 66, 71, 70], ⟨346, true, (56237/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [40, 15, 28, 67, 70, 60, 16], ⟨468, true, (128737/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [41, 3, 31, 20, 92, 90, 89], ⟨27, true, (29503/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [42, 4, 32, 21, 72, 62, 18], ⟨478, true, (113373/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [6, 10, 69, 70, 94, 92, 1], ⟨26, true, (29569/250000)⟩⟩]
def state9 : List Endpoint := [⟨26, true, (29569/250000)⟩, ⟨478, true, (113373/500000)⟩, ⟨27, true, (29503/250000)⟩, ⟨468, true, (128737/1000000)⟩, ⟨346, true, (56237/500000)⟩, ⟨126, true, (161573/500000)⟩, ⟨157, true, (116457/1000000)⟩, ⟨357, false, (254247/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [7, 11, 70, 71, 72, 34], ⟨136, true, (20011/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [43, 58, 2, 63, 95, 93, 92], ⟨27, true, (3839/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [44, 59, 3, 64, 31, 30], ⟨17, true, (155523/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,8, true⟩, [45, 60, 4, 65, 56, 55], ⟨78, false, (271103/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [46, 61, 5, 66, 49, 78], ⟨347, false, (127917/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [47, 62, 6, 67, 81, 49, 41], ⟨357, false, (233263/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [48, 63, 7, 68, 81, 28], ⟨137, true, (46557/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [47, 61, 63, 67, 23, 22, 34], ⟨237, true, (66491/250000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (66491/250000)⟩, ⟨137, true, (46557/250000)⟩, ⟨357, false, (233263/500000)⟩, ⟨347, false, (127917/250000)⟩, ⟨78, false, (271103/500000)⟩, ⟨17, true, (155523/1000000)⟩, ⟨27, true, (3839/31250)⟩, ⟨136, true, (20011/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [48, 62, 64, 68, 13, 34], ⟨267, true, (3809/20000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [49, 63, 65, 69, 29, 12, 26], ⟨478, true, (46797/200000)⟩⟩, ⟨.polynomial 60, [28, 7, 72], ⟨14, true, (429509/1000000)⟩⟩, ⟨.polynomial 61, [41, 20, 65], ⟨69, true, (364993/1000000)⟩⟩, ⟨.polynomial 1, [27, 91, 16], ⟨234, true, (339089/1000000)⟩⟩, ⟨.polynomial 2, [5, 91, 79], ⟨239, true, (112991/250000)⟩⟩, ⟨.polynomial 62, [19, 26, 73], ⟨128, true, (515951/1000000)⟩⟩, ⟨.polynomial 63, [6, 93, 69], ⟨269, true, (7529/20000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (7529/20000)⟩, ⟨128, true, (515951/1000000)⟩, ⟨239, true, (112991/250000)⟩, ⟨234, true, (339089/1000000)⟩, ⟨69, true, (364993/1000000)⟩, ⟨14, true, (429509/1000000)⟩, ⟨478, true, (46797/200000)⟩, ⟨267, true, (3809/20000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [87, 86, 27], ⟨357, true, (351463/1000000)⟩⟩, ⟨.polynomial 3, [88, 85, 25], ⟨359, true, (81991/200000)⟩⟩, ⟨.polynomial 65, [17, 87, 77], ⟨138, true, (43261/125000)⟩⟩, ⟨.polynomial 66, [88, 87, 32], ⟨389, true, (160563/500000)⟩⟩, ⟨.polynomial 5, [82, 10, 77], ⟨148, true, (83997/200000)⟩⟩, ⟨.polynomial 67, [27, 32, 81], ⟨156, true, (9373/25000)⟩⟩, ⟨.polynomial 8, [98, 21, 97, 93, 66], ⟨346, true, (1421/12500)⟩⟩, ⟨.polynomial 68, [99, 90, 97, 6, 18], ⟨358, true, (20219/125000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (20219/125000)⟩, ⟨346, true, (1421/12500)⟩, ⟨156, true, (9373/25000)⟩, ⟨148, true, (83997/200000)⟩, ⟨389, true, (160563/500000)⟩, ⟨138, true, (43261/125000)⟩, ⟨359, true, (81991/200000)⟩, ⟨357, true, (351463/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (20219/125000)⟩, ⟨346, true, (1421/12500)⟩, ⟨156, true, (9373/25000)⟩, ⟨148, true, (83997/200000)⟩, ⟨389, true, (160563/500000)⟩, ⟨138, true, (43261/125000)⟩, ⟨359, true, (81991/200000)⟩, ⟨269, true, (7529/20000)⟩, ⟨128, true, (515951/1000000)⟩, ⟨239, true, (112991/250000)⟩, ⟨234, true, (339089/1000000)⟩, ⟨69, true, (364993/1000000)⟩, ⟨14, true, (429509/1000000)⟩, ⟨137, true, (46557/250000)⟩, ⟨357, false, (233263/500000)⟩, ⟨347, false, (127917/250000)⟩, ⟨78, false, (271103/500000)⟩, ⟨27, true, (3839/31250)⟩, ⟨26, true, (29569/250000)⟩, ⟨468, true, (128737/1000000)⟩, ⟨79, true, (747/8000)⟩, ⟨457, true, (127177/1000000)⟩, ⟨268, true, (19961/200000)⟩, ⟨456, true, (127639/1000000)⟩, ⟨123, true, (317281/1000000)⟩, ⟨146, true, (361403/1000000)⟩, ⟨18, true, (227599/500000)⟩, ⟨479, true, (76251/500000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨169, false, (42817959599053/125500000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨248, false, (224387317540641/502000000000000)⟩, ⟨239, false, (688089/1000000)⟩, ⟨235, false, (688089/1000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨48, false, (258636179/502000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨238, true, (375333350609/4016000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨38, true, (5995756898193/25100000000000)⟩, ⟨35, true, (85189/125000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 22, 24, 27, 33, 34, 36, 38, 40, 45, 52, 57, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [61, 59, 60, 13, 14], ⟨136, true, (175469/1000000)⟩⟩, ⟨.polynomial 10, [13, 47, 27, 52, 33], ⟨17, true, (39813/250000)⟩⟩, ⟨.polynomial 11, [71, 48, 10, 53, 34], ⟨127, true, (215549/1000000)⟩⟩, ⟨.polynomial 70, [64, 54, 16, 57, 38], ⟨157, true, (23499/200000)⟩⟩, ⟨.polynomial 12, [68, 50, 9, 55, 36], ⟨137, true, (187221/1000000)⟩⟩, ⟨.polynomial 20, [72, 9, 71, 60, 44], ⟨789, true, (137201/1000000)⟩⟩, ⟨.polynomial 23, [16, 79, 7, 86, 74, 83, 48], ⟨236, true, (136323/1000000)⟩⟩, ⟨.polynomial 26, [55, 90, 80, 76, 33, 75, 45], ⟨16, true, (69883/250000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (69883/250000)⟩, ⟨236, true, (136323/1000000)⟩, ⟨789, true, (137201/1000000)⟩, ⟨137, true, (187221/1000000)⟩, ⟨157, true, (23499/200000)⟩, ⟨127, true, (215549/1000000)⟩, ⟨17, true, (39813/250000)⟩, ⟨136, true, (175469/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [91, 68, 76, 86, 26, 73, 48], ⟨46, true, (30183/200000)⟩⟩, ⟨.polynomial 71, [79, 8, 32, 33, 77, 70, 44], ⟨256, true, (22793/125000)⟩⟩, ⟨.polynomial 72, [64, 68, 13, 70, 63, 9, 41], ⟨346, true, (114149/1000000)⟩⟩, ⟨.polynomial 73, [62, 69, 57, 0, 14, 70, 39], ⟨136, true, (176389/1000000)⟩⟩, ⟨.polynomial 31, [37, 67, 61, 74, 63, 69, 45], ⟨467, true, (4793/25000)⟩⟩, ⟨.polynomial 32, [64, 17, 59, 75, 16, 68, 46], ⟨478, true, (248493/1000000)⟩⟩, ⟨.polynomial 33, [16, 69, 63, 20, 10, 71, 47], ⟨567, true, (44671/250000)⟩⟩, ⟨.polynomial 74, [91, 61, 36, 41, 90, 18, 46], ⟨47, true, (97441/500000)⟩⟩]
def state14 : List Endpoint := [⟨47, true, (97441/500000)⟩, ⟨567, true, (44671/250000)⟩, ⟨478, true, (248493/1000000)⟩, ⟨467, true, (4793/25000)⟩, ⟨136, true, (176389/1000000)⟩, ⟨346, true, (114149/1000000)⟩, ⟨256, true, (22793/125000)⟩, ⟨46, true, (30183/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 36, [59, 42, 36, 64, 27, 62, 45], ⟨67, true, (24499/125000)⟩⟩, ⟨.polynomial 37, [72, 25, 84, 22, 26, 63, 46], ⟨237, true, (2819/10000)⟩⟩, ⟨.polynomial 38, [61, 26, 85, 66, 25, 64, 47], ⟨267, true, (211403/1000000)⟩⟩, ⟨.polynomial 75, [46, 77, 74, 38, 81, 63, 34], ⟨689, true, (18063/125000)⟩⟩, ⟨.polynomial 39, [4, 18, 71], ⟨14, true, (223567/500000)⟩⟩, ⟨.polynomial 76, [96, 19, 17], ⟨15, true, (369747/1000000)⟩⟩, ⟨.polynomial 41, [14, 95, 70], ⟨18, true, (116383/250000)⟩⟩, ⟨.polynomial 43, [6, 43, 66], ⟨69, true, (382367/1000000)⟩⟩]
def state15 : List Endpoint := [⟨69, true, (382367/1000000)⟩, ⟨18, true, (116383/250000)⟩, ⟨15, true, (369747/1000000)⟩, ⟨14, true, (223567/500000)⟩, ⟨689, true, (18063/125000)⟩, ⟨267, true, (211403/1000000)⟩, ⟨237, true, (2819/10000)⟩, ⟨67, true, (24499/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [17, 92, 13], ⟨234, true, (21467/62500)⟩⟩, ⟨.polynomial 45, [7, 92, 80], ⟨239, true, (4679/10000)⟩⟩, ⟨.polynomial 46, [7, 48, 70], ⟨278, true, (25263/62500)⟩⟩, ⟨.polynomial 47, [8, 94, 70], ⟨269, true, (397403/1000000)⟩⟩, ⟨.polynomial 49, [17, 87, 15], ⟨347, true, (398869/1000000)⟩⟩, ⟨.polynomial 50, [89, 88, 14], ⟨357, true, (91171/250000)⟩⟩, ⟨.polynomial 52, [18, 88, 78], ⟨138, true, (362389/1000000)⟩⟩, ⟨.polynomial 53, [89, 88, 11], ⟨389, true, (41313/125000)⟩⟩]
def state16 : List Endpoint := [⟨389, true, (41313/125000)⟩, ⟨138, true, (362389/1000000)⟩, ⟨357, true, (91171/250000)⟩, ⟨347, true, (398869/1000000)⟩, ⟨269, true, (397403/1000000)⟩, ⟨278, true, (25263/62500)⟩, ⟨239, true, (4679/10000)⟩, ⟨234, true, (21467/62500)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 54, [83, 19, 81], ⟨146, true, (9443/25000)⟩⟩, ⟨.polynomial 55, [84, 19, 79], ⟨148, true, (434493/1000000)⟩⟩, ⟨.polynomial 56, [30, 19, 83], ⟨156, true, (389179/1000000)⟩⟩, ⟨.polynomial 77, [81, 80, 29], ⟨189, true, (323201/1000000)⟩⟩, ⟨.polynomial 78, [0, 68], ⟨149, true, (159973/1000000)⟩⟩, ⟨.polynomial 59, [12], ⟨123, true, (21467/62500)⟩⟩, ⟨.polynomial 79, [16], ⟨13, true, (369747/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [81, 58, 112, 30, 123, 14, 110], ⟨236, true, (69173/500000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (69173/500000)⟩, ⟨13, true, (369747/1000000)⟩, ⟨123, true, (21467/62500)⟩, ⟨149, true, (159973/1000000)⟩, ⟨189, true, (323201/1000000)⟩, ⟨156, true, (389179/1000000)⟩, ⟨148, true, (434493/1000000)⟩, ⟨146, true, (9443/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨236, true, (69173/500000)⟩, ⟨13, true, (369747/1000000)⟩, ⟨123, true, (21467/62500)⟩, ⟨149, true, (159973/1000000)⟩, ⟨156, true, (389179/1000000)⟩, ⟨148, true, (434493/1000000)⟩, ⟨146, true, (9443/25000)⟩, ⟨389, true, (41313/125000)⟩, ⟨138, true, (362389/1000000)⟩, ⟨357, true, (91171/250000)⟩, ⟨347, true, (398869/1000000)⟩, ⟨269, true, (397403/1000000)⟩, ⟨278, true, (25263/62500)⟩, ⟨239, true, (4679/10000)⟩, ⟨69, true, (382367/1000000)⟩, ⟨18, true, (116383/250000)⟩, ⟨14, true, (223567/500000)⟩, ⟨689, true, (18063/125000)⟩, ⟨237, true, (2819/10000)⟩, ⟨67, true, (24499/125000)⟩, ⟨47, true, (97441/500000)⟩, ⟨567, true, (44671/250000)⟩, ⟨478, true, (248493/1000000)⟩, ⟨467, true, (4793/25000)⟩, ⟨136, true, (176389/1000000)⟩, ⟨346, true, (114149/1000000)⟩, ⟨256, true, (22793/125000)⟩, ⟨137, true, (187221/1000000)⟩, ⟨127, true, (215549/1000000)⟩, ⟨17, true, (39813/250000)⟩, ⟨358, true, (20219/125000)⟩, ⟨359, true, (81991/200000)⟩, ⟨347, false, (127917/250000)⟩, ⟨78, false, (271103/500000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨169, false, (42817959599053/125500000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨239, false, (688089/1000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 35, 37, 38, 40, 46, 55, 56, 57, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 49, 77, 19, 80, 35, 58], ⟨456, true, (129527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [48, 18, 15, 78, 83, 72], ⟨268, true, (50709/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [48, 62, 74, 20, 73, 9], ⟨789, true, (34617/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [47, 0, 75, 15, 84, 79], ⟨79, true, (93579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [47, 10, 28, 29, 35, 61, 59], ⟨569, true, (119/500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [48, 61, 32, 15, 71, 64], ⟨157, true, (23541/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [38, 29, 70, 31, 7, 22, 35], ⟨16, true, (18153/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [39, 30, 71, 32, 9, 81, 35], ⟨126, true, (348173/1000000)⟩⟩]
def state18 : List Endpoint := [⟨126, true, (348173/1000000)⟩, ⟨16, true, (18153/62500)⟩, ⟨157, true, (23541/200000)⟩, ⟨569, true, (119/500)⟩, ⟨79, true, (93579/1000000)⟩, ⟨789, true, (34617/250000)⟩, ⟨268, true, (50709/500000)⟩, ⟨456, true, (129527/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [50, 12, 32, 73, 78, 77], ⟨346, true, (58623/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [49, 60, 31, 65, 25, 24], ⟨17, true, (41071/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [50, 61, 32, 66, 80, 52, 40], ⟨357, false, (463693/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [51, 62, 33, 67, 80, 19], ⟨137, true, (38031/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [50, 60, 62, 66, 14, 12, 25], ⟨237, true, (284091/1000000)⟩⟩, ⟨.polynomial 60, [33, 3, 69], ⟨14, true, (226083/500000)⟩⟩, ⟨.polynomial 0, [7, 91, 67], ⟨18, true, (14889/31250)⟩⟩, ⟨.polynomial 61, [34, 11, 63], ⟨69, true, (382571/1000000)⟩⟩]
def state19 : List Endpoint := [⟨69, true, (382571/1000000)⟩, ⟨18, true, (14889/31250)⟩, ⟨14, true, (226083/500000)⟩, ⟨237, true, (284091/1000000)⟩, ⟨137, true, (38031/200000)⟩, ⟨357, false, (463693/1000000)⟩, ⟨17, true, (41071/250000)⟩, ⟨346, true, (58623/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 80, [16, 42, 81], ⟨235, true, (41369/100000)⟩⟩, ⟨.polynomial 2, [4, 89, 77], ⟨239, true, (470091/1000000)⟩⟩, ⟨.polynomial 62, [10, 16, 71], ⟨128, true, (542591/1000000)⟩⟩, ⟨.polynomial 81, [10, 83, 42], ⟨347, true, (200983/500000)⟩⟩, ⟨.polynomial 3, [85, 82, 15], ⟨359, true, (53/125)⟩⟩, ⟨.polynomial 67, [15, 42, 75], ⟨156, true, (389389/1000000)⟩⟩, ⟨.polynomial 82, [5, 86, 9, 87, 11], ⟨236, true, (139949/1000000)⟩⟩, ⟨.polynomial 68, [93, 84, 91, 32, 55], ⟨358, true, (32831/200000)⟩⟩]
def state20 : List Endpoint := [⟨358, true, (32831/200000)⟩, ⟨236, true, (139949/1000000)⟩, ⟨156, true, (389389/1000000)⟩, ⟨359, true, (53/125)⟩, ⟨347, true, (200983/500000)⟩, ⟨128, true, (542591/1000000)⟩, ⟨239, true, (470091/1000000)⟩, ⟨235, true, (41369/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨358, true, (32831/200000)⟩, ⟨236, true, (139949/1000000)⟩, ⟨156, true, (389389/1000000)⟩, ⟨359, true, (53/125)⟩, ⟨347, true, (200983/500000)⟩, ⟨128, true, (542591/1000000)⟩, ⟨239, true, (470091/1000000)⟩, ⟨69, true, (382571/1000000)⟩, ⟨18, true, (14889/31250)⟩, ⟨14, true, (226083/500000)⟩, ⟨137, true, (38031/200000)⟩, ⟨357, false, (463693/1000000)⟩, ⟨346, true, (58623/500000)⟩, ⟨79, true, (93579/1000000)⟩, ⟨789, true, (34617/250000)⟩, ⟨268, true, (50709/500000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨123, true, (21467/62500)⟩, ⟨149, true, (159973/1000000)⟩, ⟨148, true, (434493/1000000)⟩, ⟨146, true, (9443/25000)⟩, ⟨389, true, (41313/125000)⟩, ⟨138, true, (362389/1000000)⟩, ⟨269, true, (397403/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 20, 21, 22, 23, 26, 27, 29, 30, 31, 32, 35, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 69, [55, 53, 54, 10, 11], ⟨136, true, (177329/1000000)⟩⟩, ⟨.polynomial 10, [10, 41, 9, 46, 31], ⟨17, true, (33431/200000)⟩⟩, ⟨.polynomial 11, [65, 42, 7, 47, 32], ⟨127, true, (44069/200000)⟩⟩, ⟨.polynomial 70, [58, 48, 13, 51, 36], ⟨157, true, (29581/250000)⟩⟩, ⟨.polynomial 15, [8, 44, 54, 49, 31], ⟨137, true, (19153/100000)⟩⟩, ⟨.polynomial 83, [43, 8, 19, 59, 42, 5, 16], ⟨689, true, (72867/500000)⟩⟩, ⟨.polynomial 71, [70, 5, 22, 23, 68, 61, 39], ⟨256, true, (187763/1000000)⟩⟩, ⟨.polynomial 73, [52, 59, 47, 19, 26, 60, 34], ⟨136, true, (9067/50000)⟩⟩]
def state21 : List Endpoint := [⟨136, true, (9067/50000)⟩, ⟨256, true, (187763/1000000)⟩, ⟨689, true, (72867/500000)⟩, ⟨137, true, (19153/100000)⟩, ⟨157, true, (29581/250000)⟩, ⟨127, true, (44069/200000)⟩, ⟨17, true, (33431/200000)⟩, ⟨136, true, (177329/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 31, [28, 57, 51, 64, 53, 59, 39], ⟨467, true, (194951/1000000)⟩⟩, ⟨.polynomial 32, [54, 30, 49, 65, 28, 58, 40], ⟨478, true, (253223/1000000)⟩⟩, ⟨.polynomial 33, [12, 59, 53, 13, 6, 61, 41], ⟨567, true, (92247/500000)⟩⟩, ⟨.polynomial 84, [61, 29, 32, 56, 60, 30, 44], ⟨789, true, (5609/40000)⟩⟩, ⟨.polynomial 74, [81, 52, 38, 20, 80, 31, 41], ⟨47, true, (100671/500000)⟩⟩, ⟨.polynomial 36, [50, 21, 26, 55, 20, 53, 41], ⟨67, true, (102183/500000)⟩⟩, ⟨.polynomial 37, [63, 19, 75, 36, 20, 54, 42], ⟨237, true, (295001/1000000)⟩⟩, ⟨.polynomial 38, [52, 20, 76, 57, 38, 55, 43], ⟨267, true, (110807/500000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (110807/500000)⟩, ⟨237, true, (295001/1000000)⟩, ⟨67, true, (102183/500000)⟩, ⟨47, true, (100671/500000)⟩, ⟨789, true, (5609/40000)⟩, ⟨567, true, (92247/500000)⟩, ⟨478, true, (253223/1000000)⟩, ⟨467, true, (194951/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 39, [3, 14, 61], ⟨14, true, (461497/1000000)⟩⟩, ⟨.polynomial 76, [85, 15, 13], ⟨15, true, (378479/1000000)⟩⟩, ⟨.polynomial 43, [4, 31, 55], ⟨69, true, (78189/200000)⟩⟩, ⟨.polynomial 44, [20, 81, 31], ⟨234, true, (70039/200000)⟩⟩, ⟨.polynomial 85, [21, 13, 74], ⟨235, true, (52589/125000)⟩⟩, ⟨.polynomial 45, [6, 82, 70], ⟨239, true, (481001/1000000)⟩⟩, ⟨.polynomial 46, [6, 37, 60], ⟨278, true, (13001/31250)⟩⟩, ⟨.polynomial 47, [7, 84, 60], ⟨269, true, (203807/500000)⟩⟩]
def state23 : List Endpoint := [⟨269, true, (203807/500000)⟩, ⟨278, true, (13001/31250)⟩, ⟨239, true, (481001/1000000)⟩, ⟨235, true, (52589/125000)⟩, ⟨234, true, (70039/200000)⟩, ⟨69, true, (78189/200000)⟩, ⟨15, true, (378479/1000000)⟩, ⟨14, true, (461497/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 49, [36, 77, 15], ⟨347, true, (405197/1000000)⟩⟩, ⟨.polynomial 50, [79, 78, 14], ⟨357, true, (185247/500000)⟩⟩, ⟨.polynomial 52, [18, 78, 68], ⟨138, true, (18367/50000)⟩⟩, ⟨.polynomial 53, [79, 78, 21], ⟨389, true, (165867/500000)⟩⟩, ⟨.polynomial 54, [73, 19, 71], ⟨146, true, (380951/1000000)⟩⟩, ⟨.polynomial 55, [74, 19, 69], ⟨148, true, (439223/1000000)⟩⟩, ⟨.polynomial 56, [26, 19, 73], ⟨156, true, (197909/500000)⟩⟩, ⟨.polynomial 77, [71, 70, 19], ⟨189, true, (13049/40000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (13049/40000)⟩, ⟨156, true, (197909/500000)⟩, ⟨148, true, (439223/1000000)⟩, ⟨146, true, (380951/1000000)⟩, ⟨389, true, (165867/500000)⟩, ⟨138, true, (18367/50000)⟩, ⟨357, true, (185247/500000)⟩, ⟨347, true, (405197/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 78, [0, 62], ⟨149, true, (161469/1000000)⟩⟩, ⟨.polynomial 59, [13], ⟨123, true, (70039/200000)⟩⟩, ⟨.polynomial 79, [16], ⟨13, true, (378479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [71, 29, 16, 101, 106, 95], ⟨268, true, (101629/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [70, 24, 97, 13, 106, 101], ⟨79, true, (93823/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [70, 8, 29, 49, 40, 83, 81], ⟨569, true, (245721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [71, 83, 33, 13, 93, 86], ⟨157, true, (23723/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [63, 30, 92, 51, 4, 22, 37], ⟨16, true, (30117/100000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (30117/100000)⟩, ⟨157, true, (23723/200000)⟩, ⟨569, true, (245721/1000000)⟩, ⟨79, true, (93823/1000000)⟩, ⟨268, true, (101629/1000000)⟩, ⟨13, true, (378479/1000000)⟩, ⟨123, true, (70039/200000)⟩, ⟨149, true, (161469/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨16, true, (30117/100000)⟩, ⟨157, true, (23723/200000)⟩, ⟨569, true, (245721/1000000)⟩, ⟨79, true, (93823/1000000)⟩, ⟨268, true, (101629/1000000)⟩, ⟨123, true, (70039/200000)⟩, ⟨149, true, (161469/1000000)⟩, ⟨156, true, (197909/500000)⟩, ⟨148, true, (439223/1000000)⟩, ⟨146, true, (380951/1000000)⟩, ⟨389, true, (165867/500000)⟩, ⟨138, true, (18367/50000)⟩, ⟨357, true, (185247/500000)⟩, ⟨269, true, (203807/500000)⟩, ⟨239, true, (481001/1000000)⟩, ⟨235, true, (52589/125000)⟩, ⟨14, true, (461497/1000000)⟩, ⟨237, true, (295001/1000000)⟩, ⟨67, true, (102183/500000)⟩, ⟨47, true, (100671/500000)⟩, ⟨789, true, (5609/40000)⟩, ⟨567, true, (92247/500000)⟩, ⟨478, true, (253223/1000000)⟩, ⟨467, true, (194951/1000000)⟩, ⟨136, true, (9067/50000)⟩, ⟨256, true, (187763/1000000)⟩, ⟨127, true, (44069/200000)⟩, ⟨358, true, (32831/200000)⟩, ⟨18, true, (14889/31250)⟩, ⟨357, false, (463693/1000000)⟩, ⟨346, true, (58623/500000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 40, 48, 51, 52, 56, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [32, 23, 61, 30, 5, 71, 26], ⟨126, true, (8841/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [41, 8, 25, 63, 68, 67], ⟨346, true, (118329/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [31, 23, 63, 64, 17, 19], ⟨236, true, (71773/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [41, 51, 25, 56, 19, 31], ⟨17, true, (33767/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [42, 52, 26, 57, 71, 44, 31], ⟨357, false, (23163/50000)⟩⟩, ⟨.polynomial 60, [24, 1, 58], ⟨14, true, (463177/1000000)⟩⟩, ⟨.polynomial 0, [6, 80, 56], ⟨18, true, (48717/100000)⟩⟩, ⟨.polynomial 61, [25, 10, 52], ⟨69, true, (391189/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (391189/1000000)⟩, ⟨18, true, (48717/100000)⟩, ⟨14, true, (463177/1000000)⟩, ⟨357, false, (23163/50000)⟩, ⟨17, true, (33767/200000)⟩, ⟨236, true, (71773/500000)⟩, ⟨346, true, (118329/1000000)⟩, ⟨126, true, (8841/25000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [5, 33, 70], ⟨235, true, (424309/1000000)⟩⟩, ⟨.polynomial 62, [8, 13, 59], ⟨128, true, (548269/1000000)⟩⟩, ⟨.polynomial 3, [72, 69, 12], ⟨359, true, (431721/1000000)⟩⟩, ⟨.polynomial 67, [12, 32, 62], ⟨156, true, (396109/1000000)⟩⟩, ⟨.polynomial 82, [3, 73, 29, 74, 7], ⟨236, true, (72201/500000)⟩⟩, ⟨.polynomial 68, [80, 71, 78, 25, 45], ⟨358, true, (165211/1000000)⟩⟩, ⟨.polynomial 10, [8, 62, 7, 67, 52], ⟨17, true, (171067/1000000)⟩⟩, ⟨.polynomial 11, [86, 63, 5, 68, 53], ⟨127, true, (221367/1000000)⟩⟩]
def state27 : List Endpoint := [⟨127, true, (221367/1000000)⟩, ⟨17, true, (171067/1000000)⟩, ⟨358, true, (165211/1000000)⟩, ⟨236, true, (72201/500000)⟩, ⟨156, true, (396109/1000000)⟩, ⟨359, true, (431721/1000000)⟩, ⟨128, true, (548269/1000000)⟩, ⟨235, true, (424309/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 83, [62, 5, 36, 78, 61, 2, 11], ⟨689, true, (29597/200000)⟩⟩, ⟨.polynomial 71, [89, 41, 48, 22, 87, 80, 58], ⟨256, true, (95039/500000)⟩⟩, ⟨.polynomial 73, [71, 78, 66, 16, 26, 79, 53], ⟨136, true, (7319/40000)⟩⟩, ⟨.polynomial 31, [28, 76, 70, 83, 72, 78, 58], ⟨467, true, (195591/1000000)⟩⟩, ⟨.polynomial 32, [73, 30, 68, 84, 28, 77, 59], ⟨478, true, (254403/1000000)⟩⟩, ⟨.polynomial 33, [9, 78, 72, 10, 22, 80, 60], ⟨567, true, (46853/250000)⟩⟩, ⟨.polynomial 86, [34, 30, 80, 78, 8, 75, 63], ⟨578, true, (54923/200000)⟩⟩, ⟨.polynomial 84, [81, 29, 33, 76, 80, 31, 64], ⟨789, true, (70701/500000)⟩⟩]
def state28 : List Endpoint := [⟨789, true, (70701/500000)⟩, ⟨578, true, (54923/200000)⟩, ⟨567, true, (46853/250000)⟩, ⟨478, true, (254403/1000000)⟩, ⟨467, true, (195591/1000000)⟩, ⟨136, true, (7319/40000)⟩, ⟨256, true, (95039/500000)⟩, ⟨689, true, (29597/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 74, [101, 72, 58, 17, 100, 32, 61], ⟨47, true, (102109/500000)⟩⟩, ⟨.polynomial 36, [70, 18, 28, 75, 17, 73, 61], ⟨67, true, (208567/1000000)⟩⟩, ⟨.polynomial 37, [83, 16, 95, 37, 40, 74, 62], ⟨237, true, (149811/500000)⟩⟩, ⟨.polynomial 38, [72, 17, 96, 77, 40, 75, 63], ⟨267, true, (112511/500000)⟩⟩, ⟨.polynomial 39, [3, 13, 81], ⟨14, true, (93657/200000)⟩⟩, ⟨.polynomial 76, [105, 14, 30], ⟨15, true, (191341/500000)⟩⟩, ⟨.polynomial 43, [4, 33, 75], ⟨69, true, (39539/100000)⟩⟩, ⟨.polynomial 44, [18, 101, 29], ⟨234, true, (355731/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (355731/1000000)⟩, ⟨69, true, (39539/100000)⟩, ⟨15, true, (191341/500000)⟩, ⟨14, true, (93657/200000)⟩, ⟨267, true, (112511/500000)⟩, ⟨237, true, (149811/500000)⟩, ⟨67, true, (208567/1000000)⟩, ⟨47, true, (102109/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨234, true, (355731/1000000)⟩, ⟨69, true, (39539/100000)⟩, ⟨15, true, (191341/500000)⟩, ⟨14, true, (93657/200000)⟩, ⟨267, true, (112511/500000)⟩, ⟨237, true, (149811/500000)⟩, ⟨67, true, (208567/1000000)⟩, ⟨47, true, (102109/500000)⟩, ⟨789, true, (70701/500000)⟩, ⟨578, true, (54923/200000)⟩, ⟨567, true, (46853/250000)⟩, ⟨478, true, (254403/1000000)⟩, ⟨467, true, (195591/1000000)⟩, ⟨136, true, (7319/40000)⟩, ⟨256, true, (95039/500000)⟩, ⟨689, true, (29597/200000)⟩, ⟨127, true, (221367/1000000)⟩, ⟨17, true, (171067/1000000)⟩, ⟨358, true, (165211/1000000)⟩, ⟨236, true, (72201/500000)⟩, ⟨359, true, (431721/1000000)⟩, ⟨18, true, (48717/100000)⟩, ⟨357, false, (23163/50000)⟩, ⟨346, true, (118329/1000000)⟩, ⟨157, true, (23723/200000)⟩, ⟨268, true, (101629/1000000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 27, 30, 33, 36, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 85, [19, 14, 57], ⟨235, true, (10687/25000)⟩⟩, ⟨.polynomial 45, [6, 65, 53], ⟨239, true, (242811/500000)⟩⟩, ⟨.polynomial 46, [6, 27, 43], ⟨278, true, (419651/1000000)⟩⟩, ⟨.polynomial 47, [7, 67, 43], ⟨269, true, (205511/500000)⟩⟩, ⟨.polynomial 50, [61, 60, 14], ⟨357, true, (93353/250000)⟩⟩, ⟨.polynomial 52, [18, 60, 50], ⟨138, true, (14759/40000)⟩⟩, ⟨.polynomial 53, [61, 60, 21], ⟨389, true, (66797/200000)⟩⟩, ⟨.polynomial 54, [55, 19, 53], ⟨146, true, (381591/1000000)⟩⟩]
def state30 : List Endpoint := [⟨146, true, (381591/1000000)⟩, ⟨389, true, (66797/200000)⟩, ⟨138, true, (14759/40000)⟩, ⟨357, true, (93353/250000)⟩, ⟨269, true, (205511/500000)⟩, ⟨278, true, (419651/1000000)⟩, ⟨239, true, (242811/500000)⟩, ⟨235, true, (10687/25000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 55, [56, 19, 51], ⟨148, true, (440403/1000000)⟩⟩, ⟨.polynomial 56, [33, 19, 55], ⟨156, true, (399027/1000000)⟩⟩, ⟨.polynomial 87, [34, 19, 53], ⟨158, true, (48623/100000)⟩⟩, ⟨.polynomial 77, [54, 53, 19], ⟨189, true, (163701/500000)⟩⟩, ⟨.polynomial 78, [0, 45], ⟨149, true, (40513/250000)⟩⟩, ⟨.polynomial 59, [13], ⟨123, true, (355731/1000000)⟩⟩, ⟨.polynomial 79, [16], ⟨13, true, (191341/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [54, 30, 16, 84, 89, 78], ⟨268, true, (102017/1000000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (102017/1000000)⟩, ⟨13, true, (191341/500000)⟩, ⟨123, true, (355731/1000000)⟩, ⟨149, true, (40513/250000)⟩, ⟨189, true, (163701/500000)⟩, ⟨158, true, (48623/100000)⟩, ⟨156, true, (399027/1000000)⟩, ⟨148, true, (440403/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [53, 24, 80, 13, 89, 84], ⟨79, true, (46993/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [53, 9, 30, 40, 37, 66, 64], ⟨569, true, (124773/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [45, 30, 74, 41, 3, 21, 35], ⟨16, true, (305981/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [46, 31, 75, 42, 5, 85, 35], ⟨126, true, (89091/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [55, 10, 33, 77, 82, 81], ⟨346, true, (118687/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [43, 31, 77, 78, 20, 26], ⟨236, true, (72983/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [55, 65, 33, 70, 25, 43], ⟨17, true, (171987/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [56, 66, 34, 71, 85, 58, 41], ⟨357, false, (46307/100000)⟩⟩]
def state32 : List Endpoint := [⟨357, false, (46307/100000)⟩, ⟨17, true, (171987/1000000)⟩, ⟨236, true, (72983/500000)⟩, ⟨346, true, (118687/1000000)⟩, ⟨126, true, (89091/250000)⟩, ⟨16, true, (305981/1000000)⟩, ⟨569, true, (124773/500000)⟩, ⟨79, true, (46993/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [57, 67, 35, 72, 75, 13], ⟨157, true, (118907/1000000)⟩⟩, ⟨.polynomial 60, [32, 2, 73], ⟨14, true, (93841/200000)⟩⟩, ⟨.polynomial 0, [7, 95, 71], ⟨18, true, (491981/1000000)⟩⟩, ⟨.polynomial 61, [33, 10, 67], ⟨69, true, (395553/1000000)⟩⟩, ⟨.polynomial 80, [6, 42, 85], ⟨235, true, (107261/250000)⟩⟩, ⟨.polynomial 62, [9, 13, 74], ⟨128, true, (551381/1000000)⟩⟩, ⟨.polynomial 3, [87, 84, 12], ⟨359, true, (217773/500000)⟩⟩, ⟨.polynomial 67, [6, 41, 77], ⟨156, true, (399319/1000000)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (399319/1000000)⟩, ⟨359, true, (217773/500000)⟩, ⟨128, true, (551381/1000000)⟩, ⟨235, true, (107261/250000)⟩, ⟨69, true, (395553/1000000)⟩, ⟨18, true, (491981/1000000)⟩, ⟨14, true, (93841/200000)⟩, ⟨157, true, (118907/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨156, true, (399319/1000000)⟩, ⟨359, true, (217773/500000)⟩, ⟨128, true, (551381/1000000)⟩, ⟨235, true, (107261/250000)⟩, ⟨69, true, (395553/1000000)⟩, ⟨18, true, (491981/1000000)⟩, ⟨14, true, (93841/200000)⟩, ⟨157, true, (118907/1000000)⟩, ⟨357, false, (46307/100000)⟩, ⟨346, true, (118687/1000000)⟩, ⟨79, true, (46993/500000)⟩, ⟨268, true, (102017/1000000)⟩, ⟨123, true, (355731/1000000)⟩, ⟨149, true, (40513/250000)⟩, ⟨148, true, (440403/1000000)⟩, ⟨146, true, (381591/1000000)⟩, ⟨389, true, (66797/200000)⟩, ⟨138, true, (14759/40000)⟩, ⟨357, true, (93353/250000)⟩, ⟨269, true, (205511/500000)⟩, ⟨239, true, (242811/500000)⟩, ⟨237, true, (149811/500000)⟩, ⟨789, true, (70701/500000)⟩, ⟨578, true, (54923/200000)⟩, ⟨136, true, (7319/40000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 15, 16, 18, 19, 23, 24, 25, 26, 27, 28, 30, 37, 40, 41, 45, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [7, 23, 42], ⟨158, true, (243261/500000)⟩⟩, ⟨.polynomial 82, [4, 56, 22, 57, 9], ⟨236, true, (7317/50000)⟩⟩, ⟨.polynomial 68, [63, 54, 61, 20, 28], ⟨358, true, (82871/500000)⟩⟩, ⟨.polynomial 10, [9, 45, 8, 50, 35], ⟨17, true, (86509/500000)⟩⟩, ⟨.polynomial 11, [69, 46, 6, 51, 36], ⟨127, true, (221927/1000000)⟩⟩, ⟨.polynomial 13, [55, 47, 52, 4, 37], ⟨157, true, (1487/12500)⟩⟩, ⟨.polynomial 83, [46, 7, 28, 62, 45, 3, 14], ⟨689, true, (149157/1000000)⟩⟩, ⟨.polynomial 71, [73, 31, 32, 19, 71, 64, 42], ⟨256, true, (9573/50000)⟩⟩]
def state34 : List Endpoint := [⟨256, true, (9573/50000)⟩, ⟨689, true, (149157/1000000)⟩, ⟨157, true, (1487/12500)⟩, ⟨127, true, (221927/1000000)⟩, ⟨17, true, (86509/500000)⟩, ⟨358, true, (82871/500000)⟩, ⟨236, true, (7317/50000)⟩, ⟨158, true, (243261/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 73, [55, 62, 50, 17, 22, 63, 37], ⟨136, true, (11463/62500)⟩⟩, ⟨.polynomial 31, [24, 60, 54, 67, 56, 62, 42], ⟨467, true, (97859/500000)⟩⟩, ⟨.polynomial 32, [57, 26, 52, 68, 24, 61, 43], ⟨478, true, (127541/500000)⟩⟩, ⟨.polynomial 33, [11, 62, 56, 12, 5, 64, 44], ⟨567, true, (188873/1000000)⟩⟩, ⟨.polynomial 86, [30, 26, 64, 62, 9, 59, 47], ⟨578, true, (276761/1000000)⟩⟩, ⟨.polynomial 84, [65, 26, 29, 60, 64, 27, 48], ⟨789, true, (28397/200000)⟩⟩, ⟨.polynomial 74, [85, 56, 42, 19, 84, 28, 45], ⟨47, true, (25671/125000)⟩⟩, ⟨.polynomial 36, [54, 20, 25, 59, 19, 57, 45], ⟨67, true, (210571/1000000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (210571/1000000)⟩, ⟨47, true, (25671/125000)⟩, ⟨789, true, (28397/200000)⟩, ⟨578, true, (276761/1000000)⟩, ⟨567, true, (188873/1000000)⟩, ⟨478, true, (127541/500000)⟩, ⟨467, true, (97859/500000)⟩, ⟨136, true, (11463/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [67, 18, 79, 33, 36, 58, 46], ⟨237, true, (4713/15625)⟩⟩, ⟨.polynomial 38, [56, 19, 80, 61, 36, 59, 47], ⟨267, true, (226421/1000000)⟩⟩, ⟨.polynomial 39, [3, 14, 65], ⟨14, true, (235693/500000)⟩⟩, ⟨.polynomial 76, [89, 15, 13], ⟨15, true, (192489/500000)⟩⟩, ⟨.polynomial 43, [4, 30, 59], ⟨69, true, (397557/1000000)⟩⟩, ⟨.polynomial 44, [19, 85, 30], ⟨234, true, (358027/1000000)⟩⟩, ⟨.polynomial 85, [20, 14, 78], ⟨235, true, (1077/2500)⟩⟩, ⟨.polynomial 45, [6, 86, 74], ⟨239, true, (30477/62500)⟩⟩]
def state36 : List Endpoint := [⟨239, true, (30477/62500)⟩, ⟨235, true, (1077/2500)⟩, ⟨234, true, (358027/1000000)⟩, ⟨69, true, (397557/1000000)⟩, ⟨15, true, (192489/500000)⟩, ⟨14, true, (235693/500000)⟩, ⟨267, true, (226421/1000000)⟩, ⟨237, true, (4713/15625)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 46, [6, 35, 64], ⟨278, true, (210719/500000)⟩⟩, ⟨.polynomial 47, [7, 88, 64], ⟨269, true, (412421/1000000)⟩⟩, ⟨.polynomial 50, [82, 81, 14], ⟨357, true, (374873/1000000)⟩⟩, ⟨.polynomial 52, [18, 81, 71], ⟨138, true, (5772/15625)⟩⟩, ⟨.polynomial 53, [82, 81, 21], ⟨389, true, (335157/1000000)⟩⟩, ⟨.polynomial 54, [76, 19, 74], ⟨146, true, (190859/500000)⟩⟩, ⟨.polynomial 55, [77, 19, 72], ⟨148, true, (220541/500000)⟩⟩, ⟨.polynomial 56, [25, 19, 76], ⟨156, true, (400833/1000000)⟩⟩]
def state37 : List Endpoint := [⟨156, true, (400833/1000000)⟩, ⟨148, true, (220541/500000)⟩, ⟨146, true, (190859/500000)⟩, ⟨389, true, (335157/1000000)⟩, ⟨138, true, (5772/15625)⟩, ⟨357, true, (374873/1000000)⟩, ⟨269, true, (412421/1000000)⟩, ⟨278, true, (210719/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 87, [26, 19, 74], ⟨158, true, (488721/1000000)⟩⟩, ⟨.polynomial 77, [75, 74, 19], ⟨189, true, (65597/200000)⟩⟩, ⟨.polynomial 78, [0, 66], ⟨149, true, (8117/50000)⟩⟩, ⟨.polynomial 59, [13], ⟨123, true, (358027/1000000)⟩⟩, ⟨.polynomial 79, [16], ⟨13, true, (192489/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [75, 30, 16, 105, 110, 99], ⟨268, true, (51109/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [74, 24, 101, 13, 110, 105], ⟨79, true, (94067/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [74, 9, 30, 48, 40, 87, 85], ⟨569, true, (125683/500000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (125683/500000)⟩, ⟨79, true, (94067/1000000)⟩, ⟨268, true, (51109/500000)⟩, ⟨13, true, (192489/500000)⟩, ⟨123, true, (358027/1000000)⟩, ⟨149, true, (8117/50000)⟩, ⟨189, true, (65597/200000)⟩, ⟨158, true, (488721/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨569, true, (125683/500000)⟩, ⟨79, true, (94067/1000000)⟩, ⟨268, true, (51109/500000)⟩, ⟨13, true, (192489/500000)⟩, ⟨123, true, (358027/1000000)⟩, ⟨149, true, (8117/50000)⟩, ⟨158, true, (488721/1000000)⟩, ⟨156, true, (400833/1000000)⟩, ⟨148, true, (220541/500000)⟩, ⟨146, true, (190859/500000)⟩, ⟨389, true, (335157/1000000)⟩, ⟨138, true, (5772/15625)⟩, ⟨357, true, (374873/1000000)⟩, ⟨269, true, (412421/1000000)⟩, ⟨239, true, (30477/62500)⟩, ⟨235, true, (1077/2500)⟩, ⟨14, true, (235693/500000)⟩, ⟨237, true, (4713/15625)⟩, ⟨67, true, (210571/1000000)⟩, ⟨47, true, (25671/125000)⟩, ⟨789, true, (28397/200000)⟩, ⟨578, true, (276761/1000000)⟩, ⟨567, true, (188873/1000000)⟩, ⟨478, true, (127541/500000)⟩, ⟨467, true, (97859/500000)⟩, ⟨136, true, (11463/62500)⟩, ⟨256, true, (9573/50000)⟩, ⟨127, true, (221927/1000000)⟩, ⟨17, true, (86509/500000)⟩, ⟨358, true, (82871/500000)⟩, ⟨18, true, (491981/1000000)⟩, ⟨357, false, (46307/100000)⟩, ⟨346, true, (118687/1000000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 45, 48, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [34, 24, 63, 32, 3, 16, 28], ⟨16, true, (12333/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [35, 25, 64, 33, 5, 74, 28], ⟨126, true, (4469/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [44, 9, 27, 66, 71, 70], ⟨346, true, (59391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [34, 25, 66, 67, 18, 20], ⟨236, true, (18387/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [44, 54, 27, 59, 20, 34], ⟨17, true, (173411/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [45, 55, 28, 60, 74, 47, 34], ⟨357, false, (231487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [46, 56, 29, 61, 64, 12], ⟨157, true, (29839/250000)⟩⟩, ⟨.polynomial 60, [26, 2, 62], ⟨14, true, (471779/1000000)⟩⟩]
def state39 : List Endpoint := [⟨14, true, (471779/1000000)⟩, ⟨157, true, (29839/250000)⟩, ⟨357, false, (231487/500000)⟩, ⟨17, true, (173411/1000000)⟩, ⟨236, true, (18387/125000)⟩, ⟨346, true, (59391/500000)⟩, ⟨126, true, (4469/12500)⟩, ⟨16, true, (12333/40000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 0, [7, 84, 60], ⟨18, true, (19773/40000)⟩⟩, ⟨.polynomial 61, [27, 10, 56], ⟨69, true, (198819/500000)⟩⟩, ⟨.polynomial 80, [6, 36, 74], ⟨235, true, (107889/250000)⟩⟩, ⟨.polynomial 62, [9, 13, 63], ⟨128, true, (276369/500000)⟩⟩, ⟨.polynomial 3, [76, 73, 12], ⟨359, true, (218683/500000)⟩⟩, ⟨.polynomial 67, [6, 35, 66], ⟨156, true, (401229/1000000)⟩⟩, ⟨.polynomial 88, [7, 35, 64], ⟨158, true, (489117/1000000)⟩⟩, ⟨.polynomial 82, [4, 78, 32, 79, 9], ⟨236, true, (147279/1000000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (147279/1000000)⟩, ⟨158, true, (489117/1000000)⟩, ⟨156, true, (401229/1000000)⟩, ⟨359, true, (218683/500000)⟩, ⟨128, true, (276369/500000)⟩, ⟨235, true, (107889/250000)⟩, ⟨69, true, (198819/500000)⟩, ⟨18, true, (19773/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 68, [85, 76, 83, 28, 50], ⟨358, true, (166007/1000000)⟩⟩, ⟨.polynomial 10, [9, 67, 8, 72, 57], ⟨17, true, (173903/1000000)⟩⟩, ⟨.polynomial 11, [91, 68, 6, 73, 58], ⟨127, true, (222171/1000000)⟩⟩, ⟨.polynomial 13, [77, 69, 74, 4, 59], ⟨157, true, (119427/1000000)⟩⟩, ⟨.polynomial 83, [68, 7, 40, 84, 67, 3, 14], ⟨689, true, (149723/1000000)⟩⟩, ⟨.polynomial 71, [95, 46, 54, 25, 93, 86, 64], ⟨256, true, (47989/250000)⟩⟩, ⟨.polynomial 73, [77, 84, 72, 19, 30, 85, 59], ⟨136, true, (91813/500000)⟩⟩, ⟨.polynomial 31, [32, 82, 76, 89, 78, 84, 64], ⟨467, true, (195743/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (195743/1000000)⟩, ⟨136, true, (91813/500000)⟩, ⟨256, true, (47989/250000)⟩, ⟨689, true, (149723/1000000)⟩, ⟨157, true, (119427/1000000)⟩, ⟨127, true, (222171/1000000)⟩, ⟨17, true, (173903/1000000)⟩, ⟨358, true, (166007/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨467, true, (195743/1000000)⟩, ⟨136, true, (91813/500000)⟩, ⟨256, true, (47989/250000)⟩, ⟨689, true, (149723/1000000)⟩, ⟨157, true, (119427/1000000)⟩, ⟨127, true, (222171/1000000)⟩, ⟨17, true, (173903/1000000)⟩, ⟨358, true, (166007/1000000)⟩, ⟨236, true, (147279/1000000)⟩, ⟨156, true, (401229/1000000)⟩, ⟨359, true, (218683/500000)⟩, ⟨128, true, (276369/500000)⟩, ⟨69, true, (198819/500000)⟩, ⟨18, true, (19773/40000)⟩, ⟨357, false, (231487/500000)⟩, ⟨346, true, (59391/500000)⟩, ⟨79, true, (94067/1000000)⟩, ⟨268, true, (51109/500000)⟩, ⟨149, true, (8117/50000)⟩, ⟨148, true, (220541/500000)⟩, ⟨389, true, (335157/1000000)⟩, ⟨138, true, (5772/15625)⟩, ⟨357, true, (374873/1000000)⟩, ⟨269, true, (412421/1000000)⟩, ⟨239, true, (30477/62500)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 18, 21, 25, 26, 29, 32, 34, 35, 36, 37, 38, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 32, [47, 20, 42, 58, 19, 51, 33], ⟨478, true, (255449/1000000)⟩⟩, ⟨.polynomial 33, [10, 52, 46, 11, 5, 54, 34], ⟨567, true, (23713/125000)⟩⟩, ⟨.polynomial 86, [24, 21, 54, 52, 9, 49, 37], ⟨578, true, (277879/1000000)⟩⟩, ⟨.polynomial 84, [55, 21, 23, 50, 54, 22, 38], ⟨789, true, (142291/1000000)⟩⟩, ⟨.polynomial 74, [75, 46, 32, 17, 74, 23, 35], ⟨47, true, (25743/125000)⟩⟩, ⟨.polynomial 36, [44, 18, 21, 49, 17, 47, 35], ⟨67, true, (105769/500000)⟩⟩, ⟨.polynomial 37, [57, 17, 69, 27, 30, 48, 36], ⟨237, true, (302447/1000000)⟩⟩, ⟨.polynomial 38, [46, 18, 70, 51, 30, 49, 37], ⟨267, true, (56753/250000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (56753/250000)⟩, ⟨237, true, (302447/1000000)⟩, ⟨67, true, (105769/500000)⟩, ⟨47, true, (25743/125000)⟩, ⟨789, true, (142291/1000000)⟩, ⟨578, true, (277879/1000000)⟩, ⟨567, true, (23713/125000)⟩, ⟨478, true, (255449/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 39, [3, 14, 55], ⟨14, true, (472847/1000000)⟩⟩, ⟨.polynomial 76, [79, 15, 13], ⟨15, true, (38633/100000)⟩⟩, ⟨.polynomial 43, [4, 26, 49], ⟨69, true, (79721/200000)⟩⟩, ⟨.polynomial 44, [19, 75, 26], ⟨234, true, (359061/1000000)⟩⟩, ⟨.polynomial 85, [20, 14, 68], ⟨235, true, (86447/200000)⟩⟩, ⟨.polynomial 45, [6, 76, 64], ⟨239, true, (488447/1000000)⟩⟩, ⟨.polynomial 46, [6, 31, 54], ⟨278, true, (42223/100000)⟩⟩, ⟨.polynomial 47, [7, 78, 54], ⟨269, true, (103253/250000)⟩⟩]
def state43 : List Endpoint := [⟨269, true, (103253/250000)⟩, ⟨278, true, (42223/100000)⟩, ⟨239, true, (488447/1000000)⟩, ⟨235, true, (86447/200000)⟩, ⟨234, true, (359061/1000000)⟩, ⟨69, true, (79721/200000)⟩, ⟨15, true, (38633/100000)⟩, ⟨14, true, (472847/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [72, 71, 14], ⟨357, true, (46963/125000)⟩⟩, ⟨.polynomial 52, [18, 71, 61], ⟨138, true, (184813/500000)⟩⟩, ⟨.polynomial 53, [72, 71, 21], ⟨389, true, (335723/1000000)⟩⟩, ⟨.polynomial 54, [66, 19, 64], ⟨146, true, (381743/1000000)⟩⟩, ⟨.polynomial 55, [67, 19, 62], ⟨148, true, (441449/1000000)⟩⟩, ⟨.polynomial 56, [25, 19, 66], ⟨156, true, (402131/1000000)⟩⟩, ⟨.polynomial 87, [26, 19, 64], ⟨158, true, (245153/500000)⟩⟩, ⟨.polynomial 77, [65, 64, 19], ⟨189, true, (328291/1000000)⟩⟩]
def state44 : List Endpoint := [⟨189, true, (328291/1000000)⟩, ⟨158, true, (245153/500000)⟩, ⟨156, true, (402131/1000000)⟩, ⟨148, true, (441449/1000000)⟩, ⟨146, true, (381743/1000000)⟩, ⟨389, true, (335723/1000000)⟩, ⟨138, true, (184813/500000)⟩, ⟨357, true, (46963/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 78, [0, 56], ⟨149, true, (40623/250000)⟩⟩, ⟨.polynomial 59, [13], ⟨123, true, (359061/1000000)⟩⟩, ⟨.polynomial 79, [16], ⟨13, true, (38633/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [65, 30, 16, 95, 100, 89], ⟨268, true, (25579/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [64, 24, 91, 13, 100, 95], ⟨79, true, (94109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [64, 9, 30, 44, 39, 77, 75], ⟨569, true, (126109/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [56, 30, 85, 45, 3, 21, 36], ⟨16, true, (4836/15625)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 31, 86, 46, 5, 96, 36], ⟨126, true, (89507/250000)⟩⟩]
def state45 : List Endpoint := [⟨126, true, (89507/250000)⟩, ⟨16, true, (4836/15625)⟩, ⟨569, true, (126109/500000)⟩, ⟨79, true, (94109/1000000)⟩, ⟨268, true, (25579/250000)⟩, ⟨13, true, (38633/100000)⟩, ⟨123, true, (359061/1000000)⟩, ⟨149, true, (40623/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [66, 10, 33, 88, 93, 92], ⟨346, true, (118829/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [47, 31, 88, 89, 20, 26], ⟨236, true, (147579/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [66, 76, 33, 81, 25, 47], ⟨17, true, (10881/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [67, 77, 34, 82, 96, 69, 42], ⟨357, false, (462927/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [68, 78, 35, 83, 86, 13], ⟨157, true, (119641/1000000)⟩⟩, ⟨.polynomial 60, [32, 2, 84], ⟨14, true, (5913/12500)⟩⟩, ⟨.polynomial 0, [7, 106, 82], ⟨18, true, (30969/62500)⟩⟩, ⟨.polynomial 61, [33, 10, 78], ⟨69, true, (398647/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (398647/1000000)⟩, ⟨18, true, (30969/62500)⟩, ⟨14, true, (5913/12500)⟩, ⟨157, true, (119641/1000000)⟩, ⟨357, false, (462927/1000000)⟩, ⟨17, true, (10881/62500)⟩, ⟨236, true, (147579/1000000)⟩, ⟨346, true, (118829/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨69, true, (398647/1000000)⟩, ⟨18, true, (30969/62500)⟩, ⟨14, true, (5913/12500)⟩, ⟨157, true, (119641/1000000)⟩, ⟨357, false, (462927/1000000)⟩, ⟨236, true, (147579/1000000)⟩, ⟨346, true, (118829/1000000)⟩, ⟨126, true, (89507/250000)⟩, ⟨569, true, (126109/500000)⟩, ⟨79, true, (94109/1000000)⟩, ⟨268, true, (25579/250000)⟩, ⟨123, true, (359061/1000000)⟩, ⟨149, true, (40623/250000)⟩, ⟨148, true, (441449/1000000)⟩, ⟨146, true, (381743/1000000)⟩, ⟨389, true, (335723/1000000)⟩, ⟨138, true, (184813/500000)⟩, ⟨357, true, (46963/125000)⟩, ⟨269, true, (103253/250000)⟩, ⟨239, true, (488447/1000000)⟩, ⟨237, true, (302447/1000000)⟩, ⟨789, true, (142291/1000000)⟩, ⟨578, true, (277879/1000000)⟩, ⟨567, true, (23713/125000)⟩, ⟨136, true, (91813/500000)⟩, ⟨256, true, (47989/250000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 19, 20, 21, 22, 23, 24, 26, 33, 36, 37, 38, 41, 42, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 80, [5, 25, 57], ⟨235, true, (86507/200000)⟩⟩, ⟨.polynomial 62, [8, 11, 46], ⟨128, true, (8646/15625)⟩⟩, ⟨.polynomial 3, [59, 56, 10], ⟨359, true, (219109/500000)⟩⟩, ⟨.polynomial 67, [6, 26, 49], ⟨156, true, (80469/200000)⟩⟩, ⟨.polynomial 88, [7, 26, 47], ⟨158, true, (12263/25000)⟩⟩, ⟨.polynomial 82, [4, 61, 25, 62, 9], ⟨236, true, (73827/500000)⟩⟩, ⟨.polynomial 68, [68, 59, 66, 23, 33], ⟨358, true, (83079/500000)⟩⟩, ⟨.polynomial 10, [9, 50, 8, 55, 40], ⟨17, true, (174343/1000000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (174343/1000000)⟩, ⟨358, true, (83079/500000)⟩, ⟨236, true, (73827/500000)⟩, ⟨158, true, (12263/25000)⟩, ⟨156, true, (80469/200000)⟩, ⟨359, true, (219109/500000)⟩, ⟨128, true, (8646/15625)⟩, ⟨235, true, (86507/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 11, [74, 51, 6, 56, 41], ⟨127, true, (5557/25000)⟩⟩, ⟨.polynomial 13, [60, 52, 57, 4, 42], ⟨157, true, (119679/1000000)⟩⟩, ⟨.polynomial 83, [51, 7, 31, 67, 50, 3, 14], ⟨689, true, (75001/500000)⟩⟩, ⟨.polynomial 71, [78, 35, 37, 22, 76, 69, 47], ⟨256, true, (192187/1000000)⟩⟩, ⟨.polynomial 73, [60, 67, 55, 18, 25, 68, 42], ⟨136, true, (91871/500000)⟩⟩, ⟨.polynomial 31, [27, 65, 59, 72, 61, 67, 47], ⟨467, true, (48937/250000)⟩⟩, ⟨.polynomial 32, [62, 29, 57, 73, 27, 66, 48], ⟨478, true, (127817/500000)⟩⟩, ⟨.polynomial 33, [11, 67, 61, 12, 5, 69, 49], ⟨567, true, (2971/15625)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (2971/15625)⟩, ⟨478, true, (127817/500000)⟩, ⟨467, true, (48937/250000)⟩, ⟨136, true, (91871/500000)⟩, ⟨256, true, (192187/1000000)⟩, ⟨689, true, (75001/500000)⟩, ⟨157, true, (119679/1000000)⟩, ⟨127, true, (5557/25000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 86, [33, 29, 69, 67, 9, 64, 52], ⟨578, true, (278507/1000000)⟩⟩, ⟨.polynomial 84, [70, 29, 32, 65, 69, 30, 53], ⟨789, true, (142447/1000000)⟩⟩, ⟨.polynomial 74, [90, 61, 47, 19, 89, 31, 50], ⟨47, true, (103119/500000)⟩⟩, ⟨.polynomial 36, [59, 20, 28, 64, 19, 62, 50], ⟨67, true, (212017/1000000)⟩⟩, ⟨.polynomial 37, [72, 18, 84, 36, 39, 63, 51], ⟨237, true, (302799/1000000)⟩⟩, ⟨.polynomial 38, [61, 19, 85, 66, 39, 64, 52], ⟨267, true, (227269/1000000)⟩⟩, ⟨.polynomial 39, [3, 14, 70], ⟨14, true, (473581/1000000)⟩⟩, ⟨.polynomial 76, [94, 15, 13], ⟨15, true, (193511/500000)⟩⟩]
def state49 : List Endpoint := [⟨15, true, (193511/500000)⟩, ⟨14, true, (473581/1000000)⟩, ⟨267, true, (227269/1000000)⟩, ⟨237, true, (302799/1000000)⟩, ⟨67, true, (212017/1000000)⟩, ⟨47, true, (103119/500000)⟩, ⟨789, true, (142447/1000000)⟩, ⟨578, true, (278507/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [4, 33, 64], ⟨69, true, (199563/500000)⟩⟩, ⟨.polynomial 44, [19, 90, 31], ⟨234, true, (359483/1000000)⟩⟩, ⟨.polynomial 85, [20, 14, 83], ⟨235, true, (432841/1000000)⟩⟩, ⟨.polynomial 45, [6, 91, 79], ⟨239, true, (488799/1000000)⟩⟩, ⟨.polynomial 46, [6, 38, 69], ⟨278, true, (84517/200000)⟩⟩, ⟨.polynomial 47, [7, 93, 69], ⟨269, true, (413269/1000000)⟩⟩, ⟨.polynomial 50, [87, 86, 14], ⟨357, true, (23509/62500)⟩⟩, ⟨.polynomial 52, [18, 86, 76], ⟨138, true, (184871/500000)⟩⟩]
def state50 : List Endpoint := [⟨138, true, (184871/500000)⟩, ⟨357, true, (23509/62500)⟩, ⟨269, true, (413269/1000000)⟩, ⟨278, true, (84517/200000)⟩, ⟨239, true, (488799/1000000)⟩, ⟨235, true, (432841/1000000)⟩, ⟨234, true, (359483/1000000)⟩, ⟨69, true, (199563/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 53, [87, 86, 21], ⟨389, true, (168001/500000)⟩⟩, ⟨.polynomial 54, [81, 19, 79], ⟨146, true, (95437/250000)⟩⟩, ⟨.polynomial 55, [82, 19, 77], ⟨148, true, (220817/500000)⟩⟩, ⟨.polynomial 56, [25, 19, 81], ⟨156, true, (402823/1000000)⟩⟩, ⟨.polynomial 87, [26, 19, 79], ⟨158, true, (245593/500000)⟩⟩, ⟨.polynomial 77, [80, 79, 19], ⟨189, true, (328447/1000000)⟩⟩, ⟨.polynomial 78, [0, 71], ⟨149, true, (162569/1000000)⟩⟩, ⟨.polynomial 59, [13], ⟨123, true, (359483/1000000)⟩⟩]
def state51 : List Endpoint := [⟨123, true, (359483/1000000)⟩, ⟨149, true, (162569/1000000)⟩, ⟨189, true, (328447/1000000)⟩, ⟨158, true, (245593/500000)⟩, ⟨156, true, (402823/1000000)⟩, ⟨148, true, (220817/500000)⟩, ⟨146, true, (95437/250000)⟩, ⟨389, true, (168001/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨123, true, (359483/1000000)⟩, ⟨149, true, (162569/1000000)⟩, ⟨158, true, (245593/500000)⟩, ⟨156, true, (402823/1000000)⟩, ⟨148, true, (220817/500000)⟩, ⟨146, true, (95437/250000)⟩, ⟨389, true, (168001/500000)⟩, ⟨138, true, (184871/500000)⟩, ⟨357, true, (23509/62500)⟩, ⟨269, true, (413269/1000000)⟩, ⟨278, true, (84517/200000)⟩, ⟨239, true, (488799/1000000)⟩, ⟨235, true, (432841/1000000)⟩, ⟨69, true, (199563/500000)⟩, ⟨15, true, (193511/500000)⟩, ⟨14, true, (473581/1000000)⟩, ⟨237, true, (302799/1000000)⟩, ⟨67, true, (212017/1000000)⟩, ⟨47, true, (103119/500000)⟩, ⟨789, true, (142447/1000000)⟩, ⟨578, true, (278507/1000000)⟩, ⟨567, true, (2971/15625)⟩, ⟨478, true, (127817/500000)⟩, ⟨467, true, (48937/250000)⟩, ⟨136, true, (91871/500000)⟩, ⟨256, true, (192187/1000000)⟩, ⟨689, true, (75001/500000)⟩, ⟨127, true, (5557/25000)⟩, ⟨17, true, (174343/1000000)⟩, ⟨358, true, (83079/500000)⟩, ⟨359, true, (219109/500000)⟩, ⟨18, true, (30969/62500)⟩, ⟨357, false, (462927/1000000)⟩, ⟨346, true, (118829/1000000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 37, 41, 44, 46, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 79, [14], ⟨13, true, (193511/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [48, 27, 14, 78, 83, 72], ⟨268, true, (25591/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [47, 21, 74, 12, 83, 78], ⟨79, true, (94131/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [47, 8, 27, 36, 33, 60, 58], ⟨569, true, (126307/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [39, 27, 68, 37, 3, 19, 32], ⟨16, true, (19381/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 28, 69, 38, 5, 79, 32], ⟨126, true, (179119/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [49, 9, 30, 71, 76, 75], ⟨346, true, (23771/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [39, 28, 71, 72, 19, 23], ⟨236, true, (73893/500000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (73893/500000)⟩, ⟨346, true, (23771/200000)⟩, ⟨126, true, (179119/500000)⟩, ⟨16, true, (19381/62500)⟩, ⟨569, true, (126307/500000)⟩, ⟨79, true, (94131/1000000)⟩, ⟨268, true, (25591/250000)⟩, ⟨13, true, (193511/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [49, 59, 30, 64, 23, 39], ⟨17, true, (4361/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [50, 60, 31, 65, 79, 52, 38], ⟨357, false, (462899/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [51, 61, 32, 66, 69, 12], ⟨157, true, (119799/1000000)⟩⟩, ⟨.polynomial 60, [29, 2, 67], ⟨14, true, (236839/500000)⟩⟩, ⟨.polynomial 0, [7, 89, 65], ⟨18, true, (15503/31250)⟩⟩, ⟨.polynomial 61, [30, 10, 61], ⟨69, true, (99787/250000)⟩⟩, ⟨.polynomial 80, [6, 39, 79], ⟨235, true, (432973/1000000)⟩⟩, ⟨.polynomial 62, [9, 13, 68], ⟨128, true, (276801/500000)⟩⟩]
def state53 : List Endpoint := [⟨128, true, (276801/500000)⟩, ⟨235, true, (432973/1000000)⟩, ⟨69, true, (99787/250000)⟩, ⟨18, true, (15503/31250)⟩, ⟨14, true, (236839/500000)⟩, ⟨157, true, (119799/1000000)⟩, ⟨357, false, (462899/1000000)⟩, ⟨17, true, (4361/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 3, [81, 78, 12], ⟨359, true, (219307/500000)⟩⟩, ⟨.polynomial 67, [6, 38, 71], ⟨156, true, (402943/1000000)⟩⟩, ⟨.polynomial 88, [7, 38, 69], ⟨158, true, (245653/500000)⟩⟩, ⟨.polynomial 82, [4, 83, 35, 84, 9], ⟨236, true, (73911/500000)⟩⟩, ⟨.polynomial 68, [90, 81, 88, 28, 55], ⟨358, true, (83119/500000)⟩⟩, ⟨.polynomial 10, [9, 72, 8, 77, 62], ⟨17, true, (43641/250000)⟩⟩, ⟨.polynomial 11, [96, 73, 6, 78, 63], ⟨127, true, (222327/1000000)⟩⟩, ⟨.polynomial 13, [82, 74, 79, 4, 64], ⟨157, true, (119821/1000000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (119821/1000000)⟩, ⟨127, true, (222327/1000000)⟩, ⟨17, true, (43641/250000)⟩, ⟨358, true, (83119/500000)⟩, ⟨236, true, (73911/500000)⟩, ⟨158, true, (245653/500000)⟩, ⟨156, true, (402943/1000000)⟩, ⟨359, true, (219307/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨157, true, (119821/1000000)⟩, ⟨127, true, (222327/1000000)⟩, ⟨17, true, (43641/250000)⟩, ⟨358, true, (83119/500000)⟩, ⟨236, true, (73911/500000)⟩, ⟨156, true, (402943/1000000)⟩, ⟨359, true, (219307/500000)⟩, ⟨128, true, (276801/500000)⟩, ⟨69, true, (99787/250000)⟩, ⟨18, true, (15503/31250)⟩, ⟨357, false, (462899/1000000)⟩, ⟨346, true, (23771/200000)⟩, ⟨79, true, (94131/1000000)⟩, ⟨268, true, (25591/250000)⟩, ⟨123, true, (359483/1000000)⟩, ⟨149, true, (162569/1000000)⟩, ⟨148, true, (220817/500000)⟩, ⟨146, true, (95437/250000)⟩, ⟨389, true, (168001/500000)⟩, ⟨138, true, (184871/500000)⟩, ⟨357, true, (23509/62500)⟩, ⟨269, true, (413269/1000000)⟩, ⟨239, true, (488799/1000000)⟩, ⟨789, true, (142447/1000000)⟩, ⟨136, true, (91871/500000)⟩, ⟨456, true, (129527/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨289, false, (867579/1000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨245, true, (25938512727/100000000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨29, true, (120215359167/1000000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 14, 17, 21, 22, 24, 25, 28, 29, 30, 31, 32, 33, 35, 43, 48, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 83, [40, 6, 23, 56, 39, 3, 10], ⟨689, true, (75069/500000)⟩⟩, ⟨.polynomial 71, [67, 25, 26, 15, 65, 58, 36], ⟨256, true, (19229/100000)⟩⟩, ⟨.polynomial 73, [49, 56, 44, 13, 18, 57, 31], ⟨136, true, (183801/1000000)⟩⟩, ⟨.polynomial 31, [20, 54, 48, 61, 50, 56, 36], ⟨467, true, (195749/1000000)⟩⟩, ⟨.polynomial 32, [51, 22, 46, 62, 20, 55, 37], ⟨478, true, (127863/500000)⟩⟩, ⟨.polynomial 33, [10, 56, 50, 11, 5, 58, 38], ⟨567, true, (190369/1000000)⟩⟩, ⟨.polynomial 86, [26, 22, 58, 56, 9, 53, 41], ⟨578, true, (55767/200000)⟩⟩, ⟨.polynomial 84, [59, 22, 25, 54, 58, 23, 42], ⟨789, true, (71263/500000)⟩⟩]
def state55 : List Endpoint := [⟨789, true, (71263/500000)⟩, ⟨578, true, (55767/200000)⟩, ⟨567, true, (190369/1000000)⟩, ⟨478, true, (127863/500000)⟩, ⟨467, true, (195749/1000000)⟩, ⟨136, true, (183801/1000000)⟩, ⟨256, true, (19229/100000)⟩, ⟨689, true, (75069/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 74, [79, 50, 36, 17, 78, 24, 39], ⟨47, true, (41277/200000)⟩⟩, ⟨.polynomial 36, [48, 18, 21, 53, 17, 51, 39], ⟨67, true, (6633/31250)⟩⟩, ⟨.polynomial 37, [61, 17, 73, 29, 32, 52, 40], ⟨237, true, (60591/200000)⟩⟩, ⟨.polynomial 38, [50, 18, 74, 55, 32, 53, 41], ⟨267, true, (11369/50000)⟩⟩, ⟨.polynomial 39, [3, 14, 59], ⟨14, true, (473949/1000000)⟩⟩, ⟨.polynomial 76, [83, 15, 13], ⟨15, true, (77477/200000)⟩⟩, ⟨.polynomial 43, [4, 26, 53], ⟨69, true, (399387/1000000)⟩⟩, ⟨.polynomial 44, [19, 79, 26], ⟨234, true, (359677/1000000)⟩⟩]
def state56 : List Endpoint := [⟨234, true, (359677/1000000)⟩, ⟨69, true, (399387/1000000)⟩, ⟨15, true, (77477/200000)⟩, ⟨14, true, (473949/1000000)⟩, ⟨267, true, (11369/50000)⟩, ⟨237, true, (60591/200000)⟩, ⟨67, true, (6633/31250)⟩, ⟨47, true, (41277/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 85, [20, 14, 72], ⟨235, true, (54139/125000)⟩⟩, ⟨.polynomial 45, [6, 80, 68], ⟨239, true, (97791/200000)⟩⟩, ⟨.polynomial 46, [6, 31, 58], ⟨278, true, (52843/125000)⟩⟩, ⟨.polynomial 50, [75, 74, 13], ⟨357, true, (376369/1000000)⟩⟩, ⟨.polynomial 52, [17, 74, 64], ⟨138, true, (369801/1000000)⟩⟩, ⟨.polynomial 53, [75, 74, 20], ⟨389, true, (168069/500000)⟩⟩, ⟨.polynomial 54, [69, 18, 67], ⟨146, true, (381749/1000000)⟩⟩, ⟨.polynomial 55, [70, 18, 65], ⟨148, true, (220863/500000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (220863/500000)⟩, ⟨146, true, (381749/1000000)⟩, ⟨389, true, (168069/500000)⟩, ⟨138, true, (369801/1000000)⟩, ⟨357, true, (376369/1000000)⟩, ⟨278, true, (52843/125000)⟩, ⟨239, true, (97791/200000)⟩, ⟨235, true, (54139/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 56, [24, 18, 69], ⟨156, true, (40319/100000)⟩⟩, ⟨.polynomial 87, [25, 18, 67], ⟨158, true, (61457/125000)⟩⟩, ⟨.polynomial 77, [68, 67, 18], ⟨189, true, (164263/500000)⟩⟩, ⟨.polynomial 78, [0, 59], ⟨149, true, (10163/62500)⟩⟩, ⟨.polynomial 59, [12], ⟨123, true, (359677/1000000)⟩⟩, ⟨.polynomial 79, [15], ⟨13, true, (77477/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [68, 29, 15, 98, 103, 92], ⟨268, true, (102387/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [67, 23, 94, 12, 103, 98], ⟨79, true, (47071/500000)⟩⟩]
def state58 : List Endpoint := [⟨79, true, (47071/500000)⟩, ⟨268, true, (102387/1000000)⟩, ⟨13, true, (77477/200000)⟩, ⟨123, true, (359677/1000000)⟩, ⟨149, true, (10163/62500)⟩, ⟨189, true, (164263/500000)⟩, ⟨158, true, (61457/125000)⟩, ⟨156, true, (40319/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [67, 9, 29, 43, 38, 80, 78], ⟨569, true, (126399/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [59, 29, 88, 44, 3, 20, 35], ⟨16, true, (155199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [60, 30, 89, 45, 5, 99, 35], ⟨126, true, (358333/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [69, 10, 32, 91, 96, 95], ⟨346, true, (29717/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,3, false⟩, [46, 30, 91, 92, 19, 25], ⟨236, true, (147881/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [69, 79, 32, 84, 24, 46], ⟨17, true, (174613/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [70, 80, 33, 85, 99, 72, 41], ⟨357, false, (92577/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [71, 81, 34, 86, 89, 13], ⟨157, true, (29971/250000)⟩⟩]
def state59 : List Endpoint := [⟨157, true, (29971/250000)⟩, ⟨357, false, (92577/200000)⟩, ⟨17, true, (174613/1000000)⟩, ⟨236, true, (147881/1000000)⟩, ⟨346, true, (29717/250000)⟩, ⟨126, true, (358333/1000000)⟩, ⟨16, true, (155199/500000)⟩, ⟨569, true, (126399/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨157, true, (29971/250000)⟩, ⟨357, false, (92577/200000)⟩, ⟨17, true, (174613/1000000)⟩, ⟨236, true, (147881/1000000)⟩, ⟨346, true, (29717/250000)⟩, ⟨126, true, (358333/1000000)⟩, ⟨16, true, (155199/500000)⟩, ⟨569, true, (126399/500000)⟩, ⟨79, true, (47071/500000)⟩, ⟨268, true, (102387/1000000)⟩, ⟨149, true, (10163/62500)⟩, ⟨148, true, (220863/500000)⟩, ⟨146, true, (381749/1000000)⟩, ⟨389, true, (168069/500000)⟩, ⟨138, true, (369801/1000000)⟩, ⟨357, true, (376369/1000000)⟩, ⟨239, true, (97791/200000)⟩, ⟨237, true, (60591/200000)⟩, ⟨67, true, (6633/31250)⟩, ⟨47, true, (41277/200000)⟩, ⟨789, true, (71263/500000)⟩, ⟨578, true, (55767/200000)⟩, ⟨567, true, (190369/1000000)⟩, ⟨467, true, (195749/1000000)⟩, ⟨256, true, (19229/100000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (4358700281/25000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 18, 19, 20, 22, 29, 30, 31, 32, 33, 34, 36, 38, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 60, [19, 2, 44], ⟨14, true, (236999/500000)⟩⟩, ⟨.polynomial 0, [7, 62, 43], ⟨18, true, (248199/500000)⟩⟩, ⟨.polynomial 61, [20, 10, 39], ⟨69, true, (199699/500000)⟩⟩, ⟨.polynomial 80, [6, 27, 55], ⟨235, true, (433171/1000000)⟩⟩, ⟨.polynomial 62, [9, 13, 46], ⟨128, true, (13843/25000)⟩⟩, ⟨.polynomial 3, [57, 54, 12], ⟨359, true, (219399/500000)⟩⟩, ⟨.polynomial 67, [6, 28, 49], ⟨156, true, (403253/1000000)⟩⟩, ⟨.polynomial 88, [7, 28, 47], ⟨158, true, (491719/1000000)⟩⟩]
def state60 : List Endpoint := [⟨158, true, (491719/1000000)⟩, ⟨156, true, (403253/1000000)⟩, ⟨359, true, (219399/500000)⟩, ⟨128, true, (13843/25000)⟩, ⟨235, true, (433171/1000000)⟩, ⟨69, true, (199699/500000)⟩, ⟨18, true, (248199/500000)⟩, ⟨14, true, (236999/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 82, [4, 59, 25, 60, 9], ⟨236, true, (147897/1000000)⟩⟩, ⟨.polynomial 68, [65, 57, 63, 24, 34], ⟨358, true, (166279/1000000)⟩⟩, ⟨.polynomial 10, [9, 50, 8, 54, 41], ⟨17, true, (43669/250000)⟩⟩, ⟨.polynomial 11, [71, 51, 6, 55, 42], ⟨127, true, (55587/250000)⟩⟩, ⟨.polynomial 13, [58, 52, 56, 4, 43], ⟨157, true, (23979/200000)⟩⟩, ⟨.polynomial 83, [51, 7, 33, 65, 50, 3, 14], ⟨689, true, (150203/1000000)⟩⟩, ⟨.polynomial 73, [58, 64, 54, 18, 25, 65, 42], ⟨136, true, (183831/1000000)⟩⟩, ⟨.polynomial 32, [59, 28, 55, 68, 26, 62, 47], ⟨478, true, (255771/1000000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (255771/1000000)⟩, ⟨136, true, (183831/1000000)⟩, ⟨689, true, (150203/1000000)⟩, ⟨157, true, (23979/200000)⟩, ⟨127, true, (55587/250000)⟩, ⟨17, true, (43669/250000)⟩, ⟨358, true, (166279/1000000)⟩, ⟨236, true, (147897/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 33, [9, 63, 59, 10, 3, 65, 48], ⟨567, true, (190481/1000000)⟩⟩, ⟨.polynomial 84, [65, 27, 30, 61, 64, 28, 51], ⟨789, true, (35641/250000)⟩⟩, ⟨.polynomial 74, [82, 58, 45, 16, 81, 29, 48], ⟨47, true, (10323/50000)⟩⟩, ⟨.polynomial 36, [56, 17, 27, 61, 16, 59, 48], ⟨67, true, (212377/1000000)⟩⟩, ⟨.polynomial 37, [67, 15, 78, 34, 36, 60, 49], ⟨237, true, (151513/500000)⟩⟩, ⟨.polynomial 39, [2, 10, 65], ⟨14, true, (59267/125000)⟩⟩, ⟨.polynomial 76, [85, 11, 9], ⟨15, true, (387571/1000000)⟩⟩, ⟨.polynomial 43, [3, 31, 60], ⟨69, true, (399519/1000000)⟩⟩]
def state62 : List Endpoint := [⟨69, true, (399519/1000000)⟩, ⟨15, true, (387571/1000000)⟩, ⟨14, true, (59267/125000)⟩, ⟨237, true, (151513/500000)⟩, ⟨67, true, (212377/1000000)⟩, ⟨47, true, (10323/50000)⟩, ⟨789, true, (35641/250000)⟩, ⟨567, true, (190481/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨69, true, (399519/1000000)⟩, ⟨15, true, (387571/1000000)⟩, ⟨14, true, (59267/125000)⟩, ⟨237, true, (151513/500000)⟩, ⟨47, true, (10323/50000)⟩, ⟨789, true, (35641/250000)⟩, ⟨567, true, (190481/1000000)⟩, ⟨478, true, (255771/1000000)⟩, ⟨136, true, (183831/1000000)⟩, ⟨689, true, (150203/1000000)⟩, ⟨157, true, (23979/200000)⟩, ⟨127, true, (55587/250000)⟩, ⟨17, true, (43669/250000)⟩, ⟨236, true, (147897/1000000)⟩, ⟨18, true, (248199/500000)⟩, ⟨357, false, (92577/200000)⟩, ⟨346, true, (29717/250000)⟩, ⟨146, true, (381749/1000000)⟩, ⟨467, true, (195749/1000000)⟩, ⟨347, false, (127917/250000)⟩, ⟨27, true, (3839/31250)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨135, false, (82051/100000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨89, false, (423190698694007/502000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (17949/100000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (85189/125000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨28, true, (72795369860757/502000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (103096786107/500000000000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 22, 25, 28, 36, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 44, [13, 51, 16], ⟨234, true, (71953/200000)⟩⟩, ⟨.polynomial 45, [4, 51, 40], ⟨239, true, (244513/500000)⟩⟩, ⟨.polynomial 52, [10, 44, 37], ⟨138, true, (369831/1000000)⟩⟩, ⟨.polynomial 53, [45, 44, 12], ⟨389, true, (336203/1000000)⟩⟩, ⟨.polynomial 55, [41, 11, 37], ⟨148, true, (441771/1000000)⟩⟩, ⟨.polynomial 56, [15, 11, 41], ⟨156, true, (25211/62500)⟩⟩, ⟨.polynomial 77, [39, 38, 11], ⟨189, true, (82141/250000)⟩⟩, ⟨.polynomial 78, [0, 32], ⟨149, true, (162627/1000000)⟩⟩]
def state63 : List Endpoint := [⟨149, true, (162627/1000000)⟩, ⟨189, true, (82141/250000)⟩, ⟨156, true, (25211/62500)⟩, ⟨148, true, (441771/1000000)⟩, ⟨389, true, (336203/1000000)⟩, ⟨138, true, (369831/1000000)⟩, ⟨239, true, (244513/500000)⟩, ⟨234, true, (71953/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 59, [7], ⟨123, true, (71953/200000)⟩⟩, ⟨.polynomial 79, [10], ⟨13, true, (387571/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [40, 19, 10, 63, 67, 59], ⟨268, true, (51199/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [30, 29, 54, 27, 1, 13, 23], ⟨16, true, (38819/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [31, 30, 55, 28, 3, 64, 23], ⟨126, true, (44797/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [40, 7, 21, 57, 61, 60], ⟨346, true, (59437/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [41, 8, 22, 58, 60, 52, 9], ⟨468, true, (132531/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [30, 21, 58, 59, 76, 74, 35], ⟨26, true, (121739/1000000)⟩⟩]
def state64 : List Endpoint := [⟨26, true, (121739/1000000)⟩, ⟨468, true, (132531/1000000)⟩, ⟨346, true, (59437/500000)⟩, ⟨126, true, (44797/125000)⟩, ⟨16, true, (38819/125000)⟩, ⟨268, true, (51199/500000)⟩, ⟨13, true, (387571/1000000)⟩, ⟨123, true, (71953/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [41, 49, 23, 53, 18, 30], ⟨17, true, (174701/1000000)⟩⟩, ⟨.polynomial 60, [21, 0, 54], ⟨14, true, (474161/1000000)⟩⟩, ⟨.polynomial 0, [6, 71, 53], ⟨18, true, (62069/125000)⟩⟩, ⟨.polynomial 89, [70, 8, 4], ⟨248, true, (327929/1000000)⟩⟩, ⟨.polynomial 62, [7, 9, 55], ⟨128, true, (276887/500000)⟩⟩, ⟨.polynomial 81, [7, 64, 39], ⟨347, true, (407623/1000000)⟩⟩, ⟨.polynomial 10, [4, 55, 3, 59, 47], ⟨17, true, (174733/1000000)⟩⟩, ⟨.polynomial 11, [75, 56, 2, 60, 48], ⟨127, true, (111179/500000)⟩⟩]
def state65 : List Endpoint := [⟨127, true, (111179/500000)⟩, ⟨17, true, (174733/1000000)⟩, ⟨347, true, (407623/1000000)⟩, ⟨128, true, (276887/500000)⟩, ⟨248, true, (327929/1000000)⟩, ⟨18, true, (62069/125000)⟩, ⟨14, true, (474161/1000000)⟩, ⟨17, true, (174701/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨127, true, (111179/500000)⟩, ⟨17, true, (174733/1000000)⟩, ⟨347, true, (407623/1000000)⟩, ⟨128, true, (276887/500000)⟩, ⟨248, true, (327929/1000000)⟩, ⟨18, true, (62069/125000)⟩, ⟨26, true, (121739/1000000)⟩, ⟨468, true, (132531/1000000)⟩, ⟨149, true, (162627/1000000)⟩, ⟨148, true, (441771/1000000)⟩, ⟨389, true, (336203/1000000)⟩, ⟨138, true, (369831/1000000)⟩, ⟨239, true, (244513/500000)⟩, ⟨146, true, (381749/1000000)⟩, ⟨457, true, (127177/1000000)⟩, ⟨478, false, (82663/250000)⟩, ⟨189, false, (54621137300510953/126002000000000000)⟩, ⟨158, false, (31484182424333/50200000000000)⟩, ⟨148, false, (25935885880993/50200000000000)⟩, ⟨139, false, (14735479278209/31375000000000)⟩, ⟨134, false, (20641299719/25000000000)⟩, ⟨128, false, (78340984011/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (64481794350029/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (27178393749/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (103404604759/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 8, 9, 16, 19, 20, 21, 22, 41, 45, 46, 47, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 61, 63, 64, 65, 68, 69, 70, 74, 75, 77, 78, 79, 80, 82, 84, 85] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 15, [2, 24, 29, 27, 15], ⟨137, true, (193121/1000000)⟩⟩, ⟨.polynomial 32, [28, 11, 25, 33, 10, 29, 20], ⟨478, true, (255793/1000000)⟩⟩, ⟨.polynomial 84, [31, 10, 12, 29, 30, 11, 22], ⟨789, true, (142583/1000000)⟩⟩, ⟨.polynomial 90, [44, 29, 38, 8, 9, 12, 24], ⟨46, true, (76073/500000)⟩⟩, ⟨.polynomial 74, [43, 28, 18, 9, 42, 13, 21], ⟨47, true, (103249/500000)⟩⟩, ⟨.polynomial 37, [33, 8, 39, 16, 17, 29, 21], ⟨237, true, (303059/1000000)⟩⟩, ⟨.polynomial 39, [1, 7, 33], ⟨14, true, (474231/1000000)⟩⟩, ⟨.polynomial 40, [3, 43, 14], ⟨48, true, (377677/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (377677/1000000)⟩, ⟨14, true, (474231/1000000)⟩, ⟨237, true, (303059/1000000)⟩, ⟨47, true, (103249/500000)⟩, ⟨46, true, (76073/500000)⟩, ⟨789, true, (142583/1000000)⟩, ⟨478, true, (255793/1000000)⟩, ⟨137, true, (193121/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 45, [2, 42, 36], ⟨239, true, (489059/1000000)⟩⟩, ⟨.polynomial 91, [8, 37, 32], ⟨139, true, (379121/1000000)⟩⟩, ⟨.polynomial 55, [37, 8, 34], ⟨148, true, (441793/1000000)⟩⟩, ⟨.polynomial 77, [35, 34, 8], ⟨189, true, (328583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [30, 36, 10, 39, 5, 17], ⟨17, true, (87373/500000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (87373/500000)⟩, ⟨189, true, (328583/1000000)⟩, ⟨148, true, (441793/1000000)⟩, ⟨139, true, (379121/1000000)⟩, ⟨239, true, (489059/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-377677/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-489059/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-327929/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-379121/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-441793/1000000),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-328583/1000000),[])]
def factor10 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-87373/500000),[])]
def factor12 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-381749/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-111179/500000),[])]
def factor18 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation25
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation25
def factor25 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor26 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state67, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (377677/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((377677/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (489059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((489059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (327929/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((327929/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨139, true, (379121/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((379121/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (441793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((441793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (328583/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((328583/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (87373/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((87373/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (381749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((381749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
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
  · have he := hb (⟨127, true, (111179/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((111179/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation25.terms (by simpa [CoordinateRelation25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((135933/1000000),(306309/1000000)), ((33779/250000),(82519/250000)), ((743149/1000000),(819009/1000000)), ((743149/1000000),(819009/1000000)), ((743149/1000000),(819009/1000000)), ((743149/1000000),(206057/250000)), ((150599/250000),(145213/200000)), ((330149/1000000),(87887/200000)), ((143737/500000),(78613/200000)), ((659843/1000000),(364889/500000)), ((95217/100000),1), ((153259841/502000000),(7553/20000)), ((9071/40000),(76729191/251000000)), ((476411/500000),1)]

def box0 : Box := [((33789/250000),(306309/1000000)), ((132573/1000000),(331451/1000000)), ((85189/125000),(204873/250000)), ((341673/500000),(82051/100000)), ((85189/125000),(82051/100000)), ((85189/125000),(167331/200000)), ((292549/500000),(728873/1000000)), ((32481/100000),(466141/1000000)), ((223641/1000000),(213971/500000)), ((302711/500000),(370367/500000)), ((11417/12500),1), ((153259841/502000000),(86913/200000)), ((132573/1000000),(76729191/251000000)), ((907827/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(33789/250000)⟩, ⟨1,1,true,(132573/1000000)⟩, ⟨2,3,true,(27319/40000)⟩, ⟨3,12,true,(132573/1000000)⟩, ⟨4,1,false,(331451/1000000)⟩, ⟨5,3,true,(341673/500000)⟩, ⟨6,2,false,(204873/250000)⟩, ⟨6,10,true,(11417/12500)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((33789/250000),(306309/1000000)), ((132573/1000000),(331451/1000000)), ((85189/125000),(204873/250000)), ((147719/200000),(82051/100000)), ((85189/125000),(82051/100000)), ((85189/125000),(165689/200000)), ((292549/500000),(728873/1000000)), ((32481/100000),(221027/500000)), ((252053/1000000),(213971/500000)), ((302711/500000),(370367/500000)), ((11417/12500),1), ((153259841/502000000),(95029/250000)), ((43331/250000),(76729191/251000000)), ((914691/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(43331/250000)⟩, ⟨8,3,true,(147719/200000)⟩, ⟨8,11,false,(95029/250000)⟩, ⟨9,5,false,(166523/200000)⟩, ⟨10,5,false,(165689/200000)⟩, ⟨10,13,true,(914691/1000000)⟩, ⟨11,8,true,(252053/1000000)⟩, ⟨12,7,false,(221027/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((33789/250000),(306309/1000000)), ((132573/1000000),(331451/1000000)), ((85189/125000),(204873/250000)), ((147719/200000),(82051/100000)), ((85189/125000),(82051/100000)), ((147719/200000),(165689/200000)), ((592361/1000000),(726943/1000000)), ((163853/500000),(221027/500000)), ((141803/500000),(103857/250000)), ((306109/500000),(146689/200000)), ((11417/12500),1), ((153259841/502000000),(95029/250000)), ((43331/250000),(76729191/251000000)), ((914691/1000000),1)]
def cutGroup2 : List Cut := [⟨13,9,false,(146689/200000)⟩, ⟨14,7,true,(163853/500000)⟩, ⟨15,6,true,(592361/1000000)⟩, ⟨16,6,false,(726943/1000000)⟩, ⟨17,8,true,(141803/500000)⟩, ⟨18,8,false,(103857/250000)⟩, ⟨19,9,true,(306109/500000)⟩, ⟨20,5,true,(147719/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((27141/200000),(306309/1000000)), ((134249/1000000),(331451/1000000)), ((147719/200000),(204873/250000)), ((147719/200000),(204873/250000)), ((147719/200000),(204873/250000)), ((147719/200000),(165689/200000)), ((592361/1000000),(726943/1000000)), ((163853/500000),(221027/500000)), ((141803/500000),(103857/250000)), ((306109/500000),(146689/200000)), ((11417/12500),1), ((153259841/502000000),(95029/250000)), ((43331/250000),(76729191/251000000)), ((914691/1000000),1)]
def cutGroup3 : List Cut := [⟨21,4,false,(204873/250000)⟩, ⟨22,0,true,(135387/1000000)⟩, ⟨23,1,true,(134187/1000000)⟩, ⟨24,3,false,(204873/250000)⟩, ⟨24,4,true,(147719/200000)⟩, ⟨25,2,true,(147719/200000)⟩, ⟨0,0,true,(27141/200000)⟩, ⟨1,1,true,(134249/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((27141/200000),(306309/1000000)), ((134249/1000000),(330433/1000000)), ((147719/200000),(163827/200000)), ((742761/1000000),(204873/250000)), ((147719/200000),(204873/250000)), ((147719/200000),(165689/200000)), ((592361/1000000),(726943/1000000)), ((163853/500000),(221027/500000)), ((141803/500000),(103857/250000)), ((306109/500000),(146689/200000)), ((189893/200000),1), ((153259841/502000000),(47269/125000)), ((22339/100000),(76729191/251000000)), ((934721/1000000),1)]
def cutGroup4 : List Cut := [⟨4,1,false,(330433/1000000)⟩, ⟨6,2,false,(163827/200000)⟩, ⟨6,10,true,(189893/200000)⟩, ⟨7,12,true,(22339/100000)⟩, ⟨7,13,true,(231447/250000)⟩, ⟨8,3,true,(742761/1000000)⟩, ⟨8,11,false,(47269/125000)⟩, ⟨9,13,true,(934721/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((27141/200000),(306309/1000000)), ((134249/1000000),(330433/1000000)), ((147719/200000),(163827/200000)), ((742761/1000000),(204873/250000)), ((147719/200000),(204873/250000)), ((147719/200000),(412779/500000)), ((595479/1000000),(726293/1000000)), ((65833/200000),(55027/125000)), ((56949/200000),(103857/250000)), ((306109/500000),(365419/500000)), ((189893/200000),1), ((153259841/502000000),(47269/125000)), ((22339/100000),(76729191/251000000)), ((949607/1000000),1)]
def cutGroup5 : List Cut := [⟨10,5,false,(412779/500000)⟩, ⟨10,13,true,(949607/1000000)⟩, ⟨12,7,false,(55027/125000)⟩, ⟨13,9,false,(365419/500000)⟩, ⟨14,7,true,(65833/200000)⟩, ⟨15,6,true,(595479/1000000)⟩, ⟨16,6,false,(726293/1000000)⟩, ⟨17,8,true,(56949/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((135789/1000000),(306309/1000000)), ((134827/1000000),(330433/1000000)), ((147719/200000),(163827/200000)), ((742761/1000000),(163827/200000)), ((147719/200000),(163827/200000)), ((742761/1000000),(412779/500000)), ((597693/1000000),(726293/1000000)), ((65833/200000),(55027/125000)), ((56949/200000),(205899/500000)), ((648617/1000000),(365419/500000)), ((189893/200000),1), ((153259841/502000000),(47269/125000)), ((22339/100000),(76729191/251000000)), ((949607/1000000),1)]
def cutGroup6 : List Cut := [⟨26,6,true,(597693/1000000)⟩, ⟨18,8,false,(205899/500000)⟩, ⟨19,9,true,(648617/1000000)⟩, ⟨20,5,true,(742761/1000000)⟩, ⟨21,4,false,(163827/200000)⟩, ⟨22,0,true,(135789/1000000)⟩, ⟨23,1,true,(134827/1000000)⟩, ⟨24,3,false,(163827/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((135903/1000000),(306309/1000000)), ((2697/20000),(82519/250000)), ((742761/1000000),(819009/1000000)), ((742761/1000000),(163827/200000)), ((742761/1000000),(163827/200000)), ((742761/1000000),(412779/500000)), ((597693/1000000),(726293/1000000)), ((65833/200000),(55027/125000)), ((56949/200000),(205899/500000)), ((648617/1000000),(365419/500000)), ((95217/100000),1), ((153259841/502000000),(47269/125000)), ((9071/40000),(76729191/251000000)), ((949607/1000000),1)]
def cutGroup7 : List Cut := [⟨24,4,true,(742761/1000000)⟩, ⟨25,2,true,(742761/1000000)⟩, ⟨0,0,true,(135903/1000000)⟩, ⟨1,1,true,(2697/20000)⟩, ⟨4,1,false,(82519/250000)⟩, ⟨6,2,false,(819009/1000000)⟩, ⟨6,10,true,(95217/100000)⟩, ⟨7,12,true,(9071/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((135903/1000000),(306309/1000000)), ((2697/20000),(82519/250000)), ((742761/1000000),(819009/1000000)), ((743149/1000000),(163827/200000)), ((742761/1000000),(163827/200000)), ((742761/1000000),(206057/250000)), ((597693/1000000),(726293/1000000)), ((330149/1000000),(87887/200000)), ((56949/200000),(201787/500000)), ((648617/1000000),(364889/500000)), ((95217/100000),1), ((153259841/502000000),(7553/20000)), ((9071/40000),(76729191/251000000)), ((476411/500000),1)]
def cutGroup8 : List Cut := [⟨8,3,true,(743149/1000000)⟩, ⟨8,11,false,(7553/20000)⟩, ⟨10,5,false,(206057/250000)⟩, ⟨10,13,true,(476411/500000)⟩, ⟨27,8,false,(201787/500000)⟩, ⟨12,7,false,(87887/200000)⟩, ⟨13,9,false,(364889/500000)⟩, ⟨14,7,true,(330149/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((135933/1000000),(306309/1000000)), ((2697/20000),(82519/250000)), ((742761/1000000),(819009/1000000)), ((743149/1000000),(163827/200000)), ((742761/1000000),(819009/1000000)), ((743149/1000000),(206057/250000)), ((150599/250000),(145213/200000)), ((330149/1000000),(87887/200000)), ((143737/500000),(78613/200000)), ((659843/1000000),(364889/500000)), ((95217/100000),1), ((153259841/502000000),(7553/20000)), ((9071/40000),(76729191/251000000)), ((476411/500000),1)]
def cutGroup9 : List Cut := [⟨28,8,true,(143737/500000)⟩, ⟨16,6,false,(145213/200000)⟩, ⟨26,6,true,(150599/250000)⟩, ⟨18,8,false,(78613/200000)⟩, ⟨19,9,true,(659843/1000000)⟩, ⟨20,5,true,(743149/1000000)⟩, ⟨21,4,false,(819009/1000000)⟩, ⟨22,0,true,(135933/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨23,1,true,(33779/250000)⟩, ⟨24,3,false,(819009/1000000)⟩, ⟨24,4,true,(743149/1000000)⟩, ⟨25,2,true,(743149/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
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
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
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
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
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
  exact coordinate_bounds p hbox hs hstate67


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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-50558997131/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10962009751/31250000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-304019149/2000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-43769508925541/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-61716563723/200000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-359425100671/1000000000000))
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
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-11493145429/200000000000))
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
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-143257318819/1000000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-77837149251/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-45671144203/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-11644417799/250000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-13429613631981/50200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-12084267981/31250000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-87521/250000))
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
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((2958195772967/62750000000000))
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
            [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((10817661981/250000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-67345114571631/251000000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-4283987929143/31375000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-25560416853/200000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-137178425031/500000000000))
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
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((2883545487089/100400000000000))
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
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((9001359007/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb22 := (Bracket.fact (1,7,8) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨179, false, (31732745702511/251000000000000)⟩, ⟨169, false, (15699655346613/50200000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨146, false, (122733773819/250000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨138, false, (246177002939/500000000000)⟩, ⟨359, false, (296117/500000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨348, false, (66237423470127/502000000000000)⟩, ⟨347, false, (567415198813/1000000000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨289, false, (420124124233781/502000000000000)⟩, ⟨269, false, (560687872809/1000000000000)⟩, ⟨128, false, (95486020869/125000000000)⟩, ⟨248, false, (55759650303617/125500000000000)⟩, ⟨239, false, (683893/1000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨78, false, (5473374529917/10040000000000)⟩, ⟨69, false, (116665094591/200000000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨18, false, (137659/200000)⟩, ⟨16, false, (19989876367/40000000000)⟩, ⟨48, false, (257882677/502000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (170836954497/627500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (249619409681/500000000000)⟩, ⟨478, true, (43569921917/200000000000)⟩, ⟨467, true, (75605928883/500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (175198338040047/502000000000000)⟩, ⟨359, true, (13725151/31375000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (743149/1000000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (429645908909/1000000000000)⟩, ⟨134, true, (743149/1000000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨129, true, (196857791543/1000000000000)⟩, ⟨128, true, (4416660614827/7843750000000)⟩, ⟨249, true, (164765886125393/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (743149/1000000)⟩, ⟨238, true, (63307502301393/502000000000000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (43769508925541/125500000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (1644691679/6250000000)⟩, ⟨58, true, (602082838401/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨14, true, (10921/25000)⟩, ⟨45, true, (2737850857/10000000000)⟩, ⟨38, true, (25631629815799/100400000000000)⟩, ⟨29, true, (141200980199/1000000000000)⟩, ⟨28, true, (955778582129/6275000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (1702949977/7812500000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (49228889313635787/126002000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((49228889313635787/126002000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (31732745702511/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((31732745702511/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,6,9) true (15699655346613/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((15699655346613/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (308958163991613/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((308958163991613/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (12900399431727/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((12900399431727/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (122733773819/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((122733773819/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (27455601251967/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((27455601251967/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (246177002939/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((246177002939/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (296117/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((296117/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (819009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((819009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (66237423470127/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((66237423470127/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (567415198813/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((567415198813/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (820349505369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((820349505369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (420124124233781/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((420124124233781/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (560687872809/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((560687872809/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (95486020869/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((95486020869/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (55759650303617/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((55759650303617/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (683893/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((683893/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (663169422411/803200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((663169422411/803200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (5473374529917/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((5473374529917/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (116665094591/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((116665094591/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (10562463703869/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((10562463703869/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (137659/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((137659/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (19989876367/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((19989876367/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (257882677/502000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((257882677/502000000))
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
    floor_seed hs (5,8,9) false (170836954497/627500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-170836954497/627500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (249619409681/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-249619409681/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,7,8) true (43569921917/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 8 false
              [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10])] ((-43569921917/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,7) false (75605928883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 7 true
              [(1,[6, 9]), (-1,[3, 6]), (-1,[9]), (-1,[7, 8]), (1,[7]), (1,[3, 8])] ((-75605928883/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (179650494631/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-179650494631/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,8) false (175198338040047/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-175198338040047/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,5,9) true (13725151/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-13725151/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (743149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-743149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (69517178924617/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-69517178924617/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (429645908909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-429645908909/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (743149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-743149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (180991/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-180991/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (196857791543/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-196857791543/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (4416660614827/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-4416660614827/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (164765886125393/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-164765886125393/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (743149/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-743149/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,8) true (63307502301393/502000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 8 false
              [(-1,[2, 11]), (1,[1, 11])] ((-63307502301393/502000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,6,9) true (43769508925541/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-43769508925541/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (1644691679/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-1644691679/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (602082838401/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-602082838401/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (10921/25000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-10921/25000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (2737850857/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-2737850857/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (25631629815799/100400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-25631629815799/100400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (141200980199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-141200980199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (955778582129/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-955778582129/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (1702949977/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-1702949977/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,6,9⟩
def clause : Clause := [[(-1,[345, 369]), (1,[346, 359]), (-1,[349, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,7,8,9⟩
def clause : Clause := [[(1,[347, 389]), (-1,[348, 379]), (-1,[349, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(1,[16, 689]), (-1,[68, 169]), (-1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,3,4,1,8⟩
def clause : Clause := [[(-1,[347, 178]), (1,[137, 478]), (-1,[378, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(1,[137, 789]), (-1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,4,7⟩
def clause : Clause := [[(1,[239, 479]), (-1,[249, 379]), (-1,[279, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,1,6,7⟩
def clause : Clause := [[(-1,[129, 679]), (1,[269, 179]), (-1,[279, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 5 1 7 8
def clause : Clause := [[(-1,[157, 389]), (-1,[178, 359]), (1,[578, 139]), (-1,[158, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 5 1 8 9
def clause : Clause := [[(-1,[158, 679]), (1,[189, 567]), (-1,[589, 167]), (-1,[159, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 2 3 6 8
def clause : Clause := [[(1,[236, 789]), (-1,[368, 279]), (-1,[268, 379]), (-1,[238, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,4,5,7,8⟩
def clause : Clause := [[(-1,[345, 378]), (1,[347, 358]), (-1,[348, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (-1,[356, 137]), (1,[357, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(1,[47, 578]), (-1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(-1,[47, 178]), (1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(1,[567, 789]), (-1,[578, 679]), (-1,[579, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨8,0,3,6,7⟩
def clause : Clause := [[(-1,[38, 678]), (-1,[68, 378]), (1,[78, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 4 6 7 8 9
def clause : Clause := [[(-1,[678, 349]), (-1,[789, 346]), (1,[689, 347]), (-1,[679, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(-1,[678, 149]), (1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 5 6 3 4 7 8
def clause : Clause := [[(1,[347, 568]), (-1,[478, 356]), (-1,[378, 456]), (-1,[348, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 1 8 5 6 7 9
def clause : Clause := [[(1,[567, 189]), (-1,[679, 158]), (-1,[579, 168]), (-1,[569, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 6 8 3 4 7 9
def clause : Clause := [[(1,[347, 689]), (-1,[479, 368]), (-1,[379, 468]), (-1,[349, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,8,4)]), (1,[(0,4,1)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,4,6,8,9⟩
def clause : Clause := [[(1,[467, 789]), (-1,[478, 679]), (-1,[479, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 5 6 7 8 9
def clause : Clause := [[(-1,[678, 359]), (-1,[789, 356]), (1,[689, 357]), (-1,[679, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(-1,[357, 148]), (1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 8 4 6 7 9
def clause : Clause := [[(1,[467, 189]), (-1,[679, 148]), (-1,[479, 168]), (-1,[469, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,4,5,8,9⟩
def clause : Clause := [[(-1,[145, 189]), (-1,[148, 159]), (1,[149, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(-1,[27, 789]), (-1,[78, 279]), (1,[79, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,4,7,8,9⟩
def clause : Clause := [[(-1,[147, 189]), (1,[148, 179]), (-1,[149, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    signed_clause hs C72.terms (by
      have hSpread := p.quad_spread (i := 7) (j := 0) (k := 3) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 1) (b := 0)
          (c := 8) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 0) (c := 8) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 1) (b := 0) (c := 8) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (1,8,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (1,8,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [66, 65, 30], ⟨18, true, (8983/20000)⟩⟩, ⟨.polynomial 1, [7, 42, 28], ⟨137, false, (12577/50000)⟩⟩, ⟨.polynomial 2, [39, 38, 33], ⟨146, true, (337211/1000000)⟩⟩, ⟨.polynomial 3, [40, 38, 31], ⟨148, true, (403849/1000000)⟩⟩, ⟨.polynomial 3, [8, 41, 32], ⟨478, false, (327961/1000000)⟩⟩, ⟨.polynomial 4, [5, 33, 32], ⟨789, false, (2047/10000)⟩⟩, ⟨.polynomial 5, [60, 52, 57, 55, 18], ⟨358, true, (80623/500000)⟩⟩, ⟨.polynomial 6, [61, 50, 57, 55, 15], ⟨346, true, (23081/200000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (23081/200000)⟩, ⟨358, true, (80623/500000)⟩, ⟨789, false, (2047/10000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨148, true, (403849/1000000)⟩, ⟨146, true, (337211/1000000)⟩, ⟨137, false, (12577/50000)⟩, ⟨18, true, (8983/20000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [59, 49, 58, 50, 19], ⟨389, true, (35951/125000)⟩⟩, ⟨.polynomial 8, [78, 37, 8, 46, 13], ⟨17, true, (80159/500000)⟩⟩, ⟨.polynomial 9, [71, 38, 68, 47, 14], ⟨127, true, (236359/1000000)⟩⟩, ⟨.polynomial 10, [51, 39, 48, 45, 15], ⟨157, true, (122843/1000000)⟩⟩, ⟨.polynomial 11, [77, 41, 76, 42, 35], ⟨689, true, (58411/500000)⟩⟩, ⟨.polynomial 12, [65, 41, 55, 50, 8], ⟨137, true, (4019/20000)⟩⟩, ⟨.polynomial 13, [56, 41, 55, 42, 12], ⟨789, true, (2149/15625)⟩⟩, ⟨.polynomial 14, [88, 2, 80, 70, 33], ⟨268, true, (99721/1000000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (99721/1000000)⟩, ⟨789, true, (2149/15625)⟩, ⟨137, true, (4019/20000)⟩, ⟨689, true, (58411/500000)⟩, ⟨157, true, (122843/1000000)⟩, ⟨127, true, (236359/1000000)⟩, ⟨17, true, (80159/500000)⟩, ⟨389, true, (35951/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [81, 1, 79, 42, 35], ⟨689, true, (70927/500000)⟩⟩, ⟨.polynomial 16, [89, 2, 80, 73, 30], ⟨79, true, (4013/40000)⟩⟩, ⟨.polynomial 17, [0, 1, 81, 43, 12], ⟨69, true, (48103/125000)⟩⟩, ⟨.polynomial 18, [78, 60, 75, 69, 36], ⟨479, true, (10287/62500)⟩⟩, ⟨.polynomial 19, [34, 21, 77, 45, 49], ⟨279, false, (3769/20000)⟩⟩, ⟨.polynomial 20, [77, 4, 76, 46, 15], ⟨269, true, (94937/250000)⟩⟩, ⟨.polynomial 20, [78, 5, 77, 47, 36], ⟨789, true, (138641/1000000)⟩⟩, ⟨.polynomial 21, [53, 98, 88, 84, 22, 83, 39], ⟨16, true, (73799/250000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (73799/250000)⟩, ⟨789, true, (138641/1000000)⟩, ⟨269, true, (94937/250000)⟩, ⟨279, false, (3769/20000)⟩, ⟨479, true, (10287/62500)⟩, ⟨69, true, (48103/125000)⟩, ⟨79, true, (4013/40000)⟩, ⟨689, true, (70927/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [61, 68, 52, 16, 20, 69, 19], ⟨136, true, (173617/1000000)⟩⟩, ⟨.polynomial 23, [22, 66, 56, 75, 62, 68, 31], ⟨467, true, (209179/1000000)⟩⟩, ⟨.polynomial 24, [63, 17, 54, 76, 22, 67, 32], ⟨478, true, (66177/250000)⟩⟩, ⟨.polynomial 25, [15, 18, 55, 74, 61, 68, 33], ⟨578, true, (69961/250000)⟩⟩, ⟨.polynomial 26, [53, 27, 10, 58, 9, 56, 28], ⟨67, true, (44479/200000)⟩⟩, ⟨.polynomial 27, [54, 87, 85, 59, 7, 57, 29], ⟨267, true, (246563/1000000)⟩⟩, ⟨.polynomial 28, [64, 55, 62, 61, 63, 56, 30], ⟨567, true, (102889/500000)⟩⟩, ⟨.polynomial 29, [75, 87, 15, 72, 93, 56, 25], ⟨236, true, (36213/250000)⟩⟩]
def state3 : List Endpoint := [⟨236, true, (36213/250000)⟩, ⟨567, true, (102889/500000)⟩, ⟨267, true, (246563/1000000)⟩, ⟨67, true, (44479/200000)⟩, ⟨578, true, (69961/250000)⟩, ⟨478, true, (66177/250000)⟩, ⟨467, true, (209179/1000000)⟩, ⟨136, true, (173617/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [100, 22, 20], ⟨15, true, (376161/1000000)⟩⟩, ⟨.polynomial 31, [9, 98, 63], ⟨18, true, (120299/250000)⟩⟩, ⟨.polynomial 32, [5, 99, 60], ⟨78, true, (81679/200000)⟩⟩, ⟨.polynomial 33, [6, 17, 60], ⟨69, true, (10393/25000)⟩⟩, ⟨.polynomial 34, [4, 96, 28], ⟨234, true, (353257/1000000)⟩⟩, ⟨.polynomial 35, [7, 21, 63], ⟨278, true, (109821/250000)⟩⟩, ⟨.polynomial 36, [8, 94, 63], ⟨269, true, (432563/1000000)⟩⟩, ⟨.polynomial 37, [51, 25, 76], ⟨347, false, (329/625)⟩⟩]
def state4 : List Endpoint := [⟨347, false, (329/625)⟩, ⟨269, true, (432563/1000000)⟩, ⟨278, true, (109821/250000)⟩, ⟨234, true, (353257/1000000)⟩, ⟨69, true, (10393/25000)⟩, ⟨78, true, (81679/200000)⟩, ⟨18, true, (120299/250000)⟩, ⟨15, true, (376161/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [88, 85, 9], ⟨357, true, (195889/500000)⟩⟩, ⟨.polynomial 39, [27, 82, 68], ⟨139, true, (7739/20000)⟩⟩, ⟨.polynomial 40, [79, 16, 73], ⟨146, true, (395179/1000000)⟩⟩, ⟨.polynomial 41, [80, 16, 71], ⟨148, true, (112677/250000)⟩⟩, ⟨.polynomial 42, [32, 13, 75], ⟨156, true, (421621/1000000)⟩⟩, ⟨.polynomial 43, [1, 45], ⟨489, true, (11143/40000)⟩⟩, ⟨.polynomial 44, [9], ⟨123, true, (353257/1000000)⟩⟩, ⟨.polynomial 45, [14], ⟨13, true, (376161/1000000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (376161/1000000)⟩, ⟨123, true, (353257/1000000)⟩, ⟨489, true, (11143/40000)⟩, ⟨156, true, (421621/1000000)⟩, ⟨148, true, (112677/250000)⟩, ⟨146, true, (395179/1000000)⟩, ⟨139, true, (7739/20000)⟩, ⟨357, true, (195889/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨13, true, (376161/1000000)⟩, ⟨123, true, (353257/1000000)⟩, ⟨489, true, (11143/40000)⟩, ⟨156, true, (421621/1000000)⟩, ⟨148, true, (112677/250000)⟩, ⟨146, true, (395179/1000000)⟩, ⟨139, true, (7739/20000)⟩, ⟨357, true, (195889/500000)⟩, ⟨347, false, (329/625)⟩, ⟨269, true, (432563/1000000)⟩, ⟨278, true, (109821/250000)⟩, ⟨69, true, (10393/25000)⟩, ⟨78, true, (81679/200000)⟩, ⟨18, true, (120299/250000)⟩, ⟨567, true, (102889/500000)⟩, ⟨267, true, (246563/1000000)⟩, ⟨67, true, (44479/200000)⟩, ⟨578, true, (69961/250000)⟩, ⟨478, true, (66177/250000)⟩, ⟨467, true, (209179/1000000)⟩, ⟨136, true, (173617/1000000)⟩, ⟨16, true, (73799/250000)⟩, ⟨789, true, (138641/1000000)⟩, ⟨279, false, (3769/20000)⟩, ⟨479, true, (10287/62500)⟩, ⟨79, true, (4013/40000)⟩, ⟨137, true, (4019/20000)⟩, ⟨127, true, (236359/1000000)⟩, ⟨17, true, (80159/500000)⟩, ⟨346, true, (23081/200000)⟩, ⟨358, true, (80623/500000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨169, false, (15699655346613/50200000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨146, false, (122733773819/250000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨138, false, (246177002939/500000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨348, false, (66237423470127/502000000000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨289, false, (420124124233781/502000000000000)⟩, ⟨128, false, (95486020869/125000000000)⟩, ⟨248, false, (55759650303617/125500000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨78, false, (5473374529917/10040000000000)⟩, ⟨69, false, (116665094591/200000000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨18, false, (137659/200000)⟩, ⟨48, false, (257882677/502000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (170836954497/627500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (249619409681/500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (13725151/31375000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (743149/1000000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (429645908909/1000000000000)⟩, ⟨134, true, (743149/1000000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨124, true, (743149/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨58, true, (602082838401/1000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩, ⟨38, true, (25631629815799/100400000000000)⟩, ⟨29, true, (141200980199/1000000000000)⟩, ⟨28, true, (955778582129/6275000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (1702949977/7812500000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 34, 37, 38, 40, 41, 43, 48, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 109, 111, 113, 115, 116, 118, 119, 120, 121, 122, 123] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 56, 82, 21, 85, 64, 63], ⟨456, true, (64567/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [48, 52, 26, 17, 86, 0, 63], ⟨457, true, (128037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,9, false⟩, [48, 54, 84, 18, 89, 25, 44], ⟨269, false, (559423/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [49, 55, 85, 19, 88, 1, 66], ⟨456, true, (129817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [50, 56, 86, 20, 87, 21], ⟨568, true, (3009/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [51, 57, 87, 21, 86, 27], ⟨689, true, (71021/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [51, 0, 17, 88, 94, 84], ⟨268, true, (104373/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [4, 58, 86, 22, 85, 1], ⟨789, true, (27797/200000)⟩⟩]
def state6 : List Endpoint := [⟨789, true, (27797/200000)⟩, ⟨268, true, (104373/1000000)⟩, ⟨689, true, (71021/500000)⟩, ⟨568, true, (3009/20000)⟩, ⟨456, true, (129817/1000000)⟩, ⟨269, false, (559423/1000000)⟩, ⟨457, true, (128037/1000000)⟩, ⟨456, true, (64567/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [50, 0, 87, 18, 95, 89], ⟨79, true, (100569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [50, 14, 29, 38, 79, 71, 68], ⟨569, true, (25893/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [51, 71, 36, 85, 87, 49], ⟨357, false, (96241/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [52, 72, 37, 86, 51, 49], ⟨378, false, (174127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 73, 38, 87, 84, 76], ⟨157, true, (64127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 74, 39, 88, 83, 75, 72], ⟨579, true, (132049/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [22, 33, 83, 43, 15, 94, 41], ⟨126, true, (186173/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [23, 34, 84, 44, 91, 41], ⟨136, true, (43837/250000)⟩⟩]
def state7 : List Endpoint := [⟨136, true, (43837/250000)⟩, ⟨126, true, (186173/500000)⟩, ⟨579, true, (132049/1000000)⟩, ⟨157, true, (64127/500000)⟩, ⟨378, false, (174127/500000)⟩, ⟨357, false, (96241/200000)⟩, ⟨569, true, (25893/100000)⟩, ⟨79, true, (100569/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [55, 19, 0, 87, 93, 92], ⟨346, true, (24627/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [56, 20, 1, 88, 91, 80, 21], ⟨468, true, (66809/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 3,1, true⟩, [7, 32, 87, 89, 90, 44], ⟨136, true, (182461/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 4,5, false⟩, [56, 72, 84, 45, 96, 83, 81], ⟨457, true, (3253/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [8, 72, 88, 89, 20, 48, 33], ⟨16, true, (303647/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,2, false⟩, [56, 75, 39, 82, 111, 110, 109], ⟨27, true, (126347/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,8, true⟩, [57, 76, 40, 83, 72, 71], ⟨78, false, (532159/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,8, true⟩, [58, 77, 41, 84, 67, 66], ⟨278, false, (141959/250000)⟩⟩]
def state8 : List Endpoint := [⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨16, true, (303647/1000000)⟩, ⟨457, true, (3253/25000)⟩, ⟨136, true, (182461/1000000)⟩, ⟨468, true, (66809/500000)⟩, ⟨346, true, (24627/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨16, true, (303647/1000000)⟩, ⟨457, true, (3253/25000)⟩, ⟨136, true, (182461/1000000)⟩, ⟨468, true, (66809/500000)⟩, ⟨346, true, (24627/200000)⟩, ⟨126, true, (186173/500000)⟩, ⟨579, true, (132049/1000000)⟩, ⟨157, true, (64127/500000)⟩, ⟨569, true, (25893/100000)⟩, ⟨79, true, (100569/1000000)⟩, ⟨268, true, (104373/1000000)⟩, ⟨689, true, (71021/500000)⟩, ⟨568, true, (3009/20000)⟩, ⟨456, true, (129817/1000000)⟩, ⟨489, true, (11143/40000)⟩, ⟨148, true, (112677/250000)⟩, ⟨146, true, (395179/1000000)⟩, ⟨139, true, (7739/20000)⟩, ⟨357, true, (195889/500000)⟩, ⟨269, true, (432563/1000000)⟩, ⟨78, true, (81679/200000)⟩, ⟨567, true, (102889/500000)⟩, ⟨67, true, (44479/200000)⟩, ⟨478, true, (66177/250000)⟩, ⟨479, true, (10287/62500)⟩, ⟨137, true, (4019/20000)⟩, ⟨358, true, (80623/500000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨169, false, (15699655346613/50200000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨146, false, (122733773819/250000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨289, false, (420124124233781/502000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨48, false, (257882677/502000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (170836954497/627500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (249619409681/500000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (743149/1000000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (743149/1000000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩, ⟨38, true, (25631629815799/100400000000000)⟩, ⟨29, true, (141200980199/1000000000000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 17, 18, 19, 20, 26, 28, 29, 30, 31, 33, 36, 38, 40, 42, 48, 50, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101, 103, 105, 106, 108, 109, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [34, 46, 26, 53, 38, 65], ⟨347, false, (506641/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [35, 47, 27, 54, 68, 38, 30], ⟨357, false, (460687/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,8, false⟩, [36, 48, 28, 55, 57, 35], ⟨578, false, (46987/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [35, 46, 48, 52, 69, 10, 67], ⟨347, true, (435611/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [36, 47, 49, 53, 22, 10, 21], ⟨478, true, (33877/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [37, 48, 50, 54, 57, 20, 55], ⟨578, true, (72597/250000)⟩⟩, ⟨.polynomial 0, [9, 76, 54], ⟨18, true, (489647/1000000)⟩⟩, ⟨.polynomial 46, [32, 19, 50], ⟨69, true, (103991/250000)⟩⟩]
def state9 : List Endpoint := [⟨69, true, (103991/250000)⟩, ⟨18, true, (489647/1000000)⟩, ⟨578, true, (72597/250000)⟩, ⟨478, true, (33877/125000)⟩, ⟨347, true, (435611/1000000)⟩, ⟨578, false, (46987/125000)⟩, ⟨357, false, (460687/1000000)⟩, ⟨347, false, (506641/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [16, 21, 56], ⟨128, true, (569719/1000000)⟩⟩, ⟨.polynomial 48, [7, 71, 70], ⟨567, false, (274687/1000000)⟩⟩, ⟨.polynomial 49, [72, 69, 21], ⟨359, true, (44493/100000)⟩⟩, ⟨.polynomial 50, [71, 70, 25], ⟨389, true, (164021/500000)⟩⟩, ⟨.polynomial 3, [65, 7, 58], ⟨148, true, (57127/125000)⟩⟩, ⟨.polynomial 51, [23, 37, 62], ⟨156, true, (53379/125000)⟩⟩, ⟨.polynomial 52, [24, 8, 60], ⟨158, true, (255821/500000)⟩⟩, ⟨.polynomial 53, [82, 20, 81, 77, 52], ⟨346, true, (124707/1000000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (124707/1000000)⟩, ⟨158, true, (255821/500000)⟩, ⟨156, true, (53379/125000)⟩, ⟨148, true, (57127/125000)⟩, ⟨389, true, (164021/500000)⟩, ⟨359, true, (44493/100000)⟩, ⟨567, false, (274687/1000000)⟩, ⟨128, true, (569719/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [83, 74, 81, 37, 15], ⟨358, true, (2681/15625)⟩⟩, ⟨.polynomial 55, [80, 78, 79, 45, 15], ⟨136, true, (190587/1000000)⟩⟩, ⟨.polynomial 56, [84, 69, 38, 74, 55], ⟨149, true, (169263/1000000)⟩⟩, ⟨.polynomial 57, [90, 14, 42, 23, 16], ⟨47, true, (208421/1000000)⟩⟩, ⟨.polynomial 58, [0, 66, 43, 73, 50], ⟨17, true, (17491/100000)⟩⟩, ⟨.polynomial 12, [17, 67, 79, 74, 51], ⟨137, true, (101321/500000)⟩⟩, ⟨.polynomial 59, [16, 65, 31, 66, 12], ⟨789, true, (143023/1000000)⟩⟩, ⟨.polynomial 60, [96, 67, 93, 81, 24], ⟨368, true, (93373/1000000)⟩⟩]
def state11 : List Endpoint := [⟨368, true, (93373/1000000)⟩, ⟨789, true, (143023/1000000)⟩, ⟨137, true, (101321/500000)⟩, ⟨17, true, (17491/100000)⟩, ⟨47, true, (208421/1000000)⟩, ⟨149, true, (169263/1000000)⟩, ⟨136, true, (190587/1000000)⟩, ⟨358, true, (2681/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [98, 1, 93, 92, 63], ⟨79, true, (81/800)⟩⟩, ⟨.polynomial 61, [69, 89, 2, 9, 68, 90, 24], ⟨689, true, (76977/500000)⟩⟩, ⟨.polynomial 62, [82, 2, 13, 88, 81, 8, 59], ⟨346, true, (125113/1000000)⟩⟩, ⟨.polynomial 22, [80, 3, 73, 0, 14, 88, 57], ⟨136, true, (2993/15625)⟩⟩, ⟨.polynomial 23, [47, 85, 77, 92, 81, 87, 64], ⟨467, true, (443/2000)⟩⟩, ⟨.polynomial 24, [82, 17, 75, 93, 16, 86, 65], ⟨478, true, (284603/1000000)⟩⟩, ⟨.polynomial 63, [16, 87, 79, 19, 40, 89, 66], ⟨567, true, (106299/500000)⟩⟩, ⟨.polynomial 25, [41, 19, 77, 20, 16, 88, 67], ⟨578, true, (299479/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (299479/1000000)⟩, ⟨567, true, (106299/500000)⟩, ⟨478, true, (284603/1000000)⟩, ⟨467, true, (443/2000)⟩, ⟨136, true, (2993/15625)⟩, ⟨346, true, (125113/1000000)⟩, ⟨689, true, (76977/500000)⟩, ⟨79, true, (81/800)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, true, (299479/1000000)⟩, ⟨567, true, (106299/500000)⟩, ⟨478, true, (284603/1000000)⟩, ⟨467, true, (443/2000)⟩, ⟨136, true, (2993/15625)⟩, ⟨346, true, (125113/1000000)⟩, ⟨689, true, (76977/500000)⟩, ⟨79, true, (81/800)⟩, ⟨368, true, (93373/1000000)⟩, ⟨137, true, (101321/500000)⟩, ⟨17, true, (17491/100000)⟩, ⟨149, true, (169263/1000000)⟩, ⟨358, true, (2681/15625)⟩, ⟨158, true, (255821/500000)⟩, ⟨148, true, (57127/125000)⟩, ⟨359, true, (44493/100000)⟩, ⟨128, true, (569719/1000000)⟩, ⟨69, true, (103991/250000)⟩, ⟨18, true, (489647/1000000)⟩, ⟨357, false, (460687/1000000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨457, true, (3253/25000)⟩, ⟨468, true, (66809/500000)⟩, ⟨579, true, (132049/1000000)⟩, ⟨157, true, (64127/500000)⟩, ⟨569, true, (25893/100000)⟩, ⟨268, true, (104373/1000000)⟩, ⟨456, true, (129817/1000000)⟩, ⟨269, true, (432563/1000000)⟩, ⟨479, true, (10287/62500)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨146, false, (122733773819/250000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨289, false, (420124124233781/502000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨48, false, (257882677/502000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (170836954497/627500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (743149/1000000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (743149/1000000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩, ⟨38, true, (25631629815799/100400000000000)⟩, ⟨29, true, (141200980199/1000000000000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 17, 19, 21, 23, 24, 25, 30, 31, 32, 33, 34, 36, 38, 41, 42, 43, 45, 48, 54, 59, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [46, 11, 6, 54, 45, 14, 37], ⟨789, true, (73901/500000)⟩⟩, ⟨.polynomial 65, [3, 63, 60, 31, 66, 2, 21], ⟨568, true, (32551/200000)⟩⟩, ⟨.polynomial 26, [47, 20, 9, 52, 19, 50, 36], ⟨67, true, (239667/1000000)⟩⟩, ⟨.polynomial 27, [48, 19, 71, 53, 34, 51, 37], ⟨267, true, (52143/200000)⟩⟩, ⟨.polynomial 66, [49, 17, 30, 54, 32, 52, 38], ⟨567, true, (42971/200000)⟩⟩, ⟨.polynomial 67, [37, 13, 63, 30, 69, 51, 25], ⟨689, true, (7827/50000)⟩⟩, ⟨.polynomial 30, [77, 16, 33], ⟨15, true, (99041/250000)⟩⟩, ⟨.polynomial 33, [4, 14, 52], ⟨69, true, (433917/1000000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (433917/1000000)⟩, ⟨15, true, (99041/250000)⟩, ⟨689, true, (7827/50000)⟩, ⟨567, true, (42971/200000)⟩, ⟨267, true, (52143/200000)⟩, ⟨67, true, (239667/1000000)⟩, ⟨568, true, (32551/200000)⟩, ⟨789, true, (73901/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [4, 37, 54], ⟨278, true, (57261/125000)⟩⟩, ⟨.polynomial 68, [14, 70, 12], ⟨347, true, (439613/1000000)⟩⟩, ⟨.polynomial 38, [72, 71, 5], ⟨357, true, (80171/200000)⟩⟩, ⟨.polynomial 69, [15, 19, 61], ⟨138, true, (15117/40000)⟩⟩, ⟨.polynomial 70, [73, 20, 58], ⟨378, true, (279373/1000000)⟩⟩, ⟨.polynomial 40, [67, 16, 64], ⟨146, true, (163/400)⟩⟩, ⟨.polynomial 41, [50, 16, 62], ⟨147, false, (68179/500000)⟩⟩, ⟨.polynomial 41, [69, 17, 63], ⟨148, true, (470603/1000000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (470603/1000000)⟩, ⟨147, false, (68179/500000)⟩, ⟨146, true, (163/400)⟩, ⟨378, true, (279373/1000000)⟩, ⟨138, true, (15117/40000)⟩, ⟨357, true, (80171/200000)⟩, ⟨347, true, (439613/1000000)⟩, ⟨278, true, (57261/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [43, 11, 67], ⟨156, true, (436109/1000000)⟩⟩, ⟨.polynomial 71, [44, 17, 65], ⟨158, true, (520733/1000000)⟩⟩, ⟨.polynomial 72, [62, 15, 21], ⟨14, true, (60857/125000)⟩⟩, ⟨.polynomial 45, [12], ⟨13, true, (99041/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,8, false⟩, [42, 66, 90, 17, 93, 7], ⟨368, true, (46719/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [43, 67, 91, 18, 93, 45, 77], ⟨456, true, (131081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [64, 16, 14, 92, 65, 56], ⟨169, false, (31251/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [64, 22, 91, 14, 97, 92], ⟨79, true, (102057/1000000)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (102057/1000000)⟩, ⟨169, false, (31251/100000)⟩, ⟨456, true, (131081/1000000)⟩, ⟨368, true, (46719/500000)⟩, ⟨13, true, (99041/250000)⟩, ⟨14, true, (60857/125000)⟩, ⟨158, true, (520733/1000000)⟩, ⟨156, true, (436109/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [64, 10, 28, 29, 39, 79, 77], ⟨569, true, (267817/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [65, 79, 34, 15, 88, 82], ⟨157, true, (1029/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 80, 35, 16, 41, 81, 79], ⟨579, true, (132897/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [47, 30, 88, 32, 7, 8, 37], ⟨16, true, (164451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [67, 11, 32, 90, 95, 94], ⟨346, true, (31679/250000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [48, 24, 90, 91, 69, 86, 14], ⟨146, false, (480399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,7, true⟩, [49, 25, 91, 92, 50, 54], ⟨467, false, (13791/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [67, 79, 33, 85, 98, 70, 43], ⟨357, false, (7169/15625)⟩⟩]
def state16 : List Endpoint := [⟨357, false, (7169/15625)⟩, ⟨467, false, (13791/50000)⟩, ⟨146, false, (480399/1000000)⟩, ⟨346, true, (31679/250000)⟩, ⟨16, true, (164451/500000)⟩, ⟨579, true, (132897/1000000)⟩, ⟨157, true, (1029/8000)⟩, ⟨569, true, (267817/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, false, (7169/15625)⟩, ⟨467, false, (13791/50000)⟩, ⟨146, false, (480399/1000000)⟩, ⟨346, true, (31679/250000)⟩, ⟨16, true, (164451/500000)⟩, ⟨579, true, (132897/1000000)⟩, ⟨157, true, (1029/8000)⟩, ⟨569, true, (267817/1000000)⟩, ⟨79, true, (102057/1000000)⟩, ⟨169, false, (31251/100000)⟩, ⟨456, true, (131081/1000000)⟩, ⟨368, true, (46719/500000)⟩, ⟨158, true, (520733/1000000)⟩, ⟨148, true, (470603/1000000)⟩, ⟨146, true, (163/400)⟩, ⟨138, true, (15117/40000)⟩, ⟨357, true, (80171/200000)⟩, ⟨689, true, (7827/50000)⟩, ⟨67, true, (239667/1000000)⟩, ⟨568, true, (32551/200000)⟩, ⟨478, true, (284603/1000000)⟩, ⟨467, true, (443/2000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨479, true, (10287/62500)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨289, false, (420124124233781/502000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (170836954497/627500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (743149/1000000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (743149/1000000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩, ⟨38, true, (25631629815799/100400000000000)⟩, ⟨29, true, (141200980199/1000000000000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 18, 20, 21, 26, 29, 30, 34, 35, 52, 53, 54, 55, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [30, 40, 20, 46, 57, 15], ⟨137, true, (40571/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 38, 40, 44, 13, 20, 45], ⟨578, true, (30187/100000)⟩⟩, ⟨.polynomial 0, [6, 63, 44], ⟨18, true, (257451/500000)⟩⟩, ⟨.polynomial 46, [21, 11, 40], ⟨69, true, (108681/250000)⟩⟩, ⟨.polynomial 73, [7, 56, 25], ⟨347, true, (6894/15625)⟩⟩, ⟨.polynomial 49, [58, 56, 12], ⟨359, true, (453817/1000000)⟩⟩, ⟨.polynomial 1, [5, 56, 45], ⟨139, true, (77771/200000)⟩⟩, ⟨.polynomial 74, [59, 18, 45], ⟨378, true, (139719/500000)⟩⟩]
def state17 : List Endpoint := [⟨378, true, (139719/500000)⟩, ⟨139, true, (77771/200000)⟩, ⟨359, true, (453817/1000000)⟩, ⟨347, true, (6894/15625)⟩, ⟨69, true, (108681/250000)⟩, ⟨18, true, (257451/500000)⟩, ⟨578, true, (30187/100000)⟩, ⟨137, true, (40571/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 50, [19, 59, 25], ⟨389, true, (171489/500000)⟩⟩, ⟨.polynomial 52, [15, 7, 49], ⟨158, true, (104699/200000)⟩⟩, ⟨.polynomial 54, [68, 2, 66, 26, 32], ⟨358, true, (173407/1000000)⟩⟩, ⟨.polynomial 55, [65, 63, 64, 10, 11], ⟨136, true, (767/4000)⟩⟩, ⟨.polynomial 75, [66, 58, 11, 61, 45], ⟨157, true, (128671/1000000)⟩⟩, ⟨.polynomial 56, [70, 58, 6, 62, 45], ⟨149, true, (169681/1000000)⟩⟩, ⟨.polynomial 12, [9, 54, 6, 60, 41], ⟨137, true, (51089/250000)⟩⟩, ⟨.polynomial 76, [35, 52, 41, 53, 16], ⟨789, true, (151457/1000000)⟩⟩]
def state18 : List Endpoint := [⟨789, true, (151457/1000000)⟩, ⟨137, true, (51089/250000)⟩, ⟨149, true, (169681/1000000)⟩, ⟨157, true, (128671/1000000)⟩, ⟨136, true, (767/4000)⟩, ⟨358, true, (173407/1000000)⟩, ⟨158, true, (104699/200000)⟩, ⟨389, true, (171489/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 60, [79, 54, 77, 8, 40], ⟨368, true, (93449/1000000)⟩⟩, ⟨.polynomial 16, [81, 1, 77, 76, 51], ⟨79, true, (102673/1000000)⟩⟩, ⟨.polynomial 77, [32, 12, 59, 76, 4, 71, 50], ⟨469, true, (1917/6250)⟩⟩, ⟨.polynomial 78, [57, 13, 3, 72, 56, 8, 19], ⟨689, true, (31567/200000)⟩⟩, ⟨.polynomial 62, [69, 3, 33, 73, 68, 8, 49], ⟨346, true, (31841/250000)⟩⟩, ⟨.polynomial 22, [67, 4, 61, 0, 34, 73, 48], ⟨136, true, (39213/200000)⟩⟩, ⟨.polynomial 24, [68, 13, 62, 77, 35, 72, 53], ⟨478, true, (58133/200000)⟩⟩, ⟨.polynomial 79, [39, 36, 15, 72, 12, 69, 56], ⟨578, true, (38851/125000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (38851/125000)⟩, ⟨478, true, (58133/200000)⟩, ⟨136, true, (39213/200000)⟩, ⟨346, true, (31841/250000)⟩, ⟨689, true, (31567/200000)⟩, ⟨469, true, (1917/6250)⟩, ⟨79, true, (102673/1000000)⟩, ⟨368, true, (93449/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [62, 10, 4, 70, 61, 37, 26], ⟨789, true, (154507/1000000)⟩⟩, ⟨.polynomial 26, [62, 22, 7, 67, 21, 65, 53], ⟨67, true, (250483/1000000)⟩⟩, ⟨.polynomial 80, [63, 39, 52, 68, 7, 66, 54], ⟨467, true, (14013/62500)⟩⟩, ⟨.polynomial 66, [64, 17, 32, 69, 34, 67, 55], ⟨567, true, (219993/1000000)⟩⟩, ⟨.polynomial 32, [2, 89, 66], ⟨78, true, (436483/1000000)⟩⟩, ⟨.polynomial 33, [3, 11, 66], ⟨69, true, (111539/250000)⟩⟩, ⟨.polynomial 68, [9, 82, 3], ⟨347, true, (111143/250000)⟩⟩, ⟨.polynomial 38, [84, 83, 3], ⟨357, true, (405993/1000000)⟩⟩]
def state20 : List Endpoint := [⟨357, true, (405993/1000000)⟩, ⟨347, true, (111143/250000)⟩, ⟨69, true, (111539/250000)⟩, ⟨78, true, (436483/1000000)⟩, ⟨567, true, (219993/1000000)⟩, ⟨467, true, (14013/62500)⟩, ⟨67, true, (250483/1000000)⟩, ⟨789, true, (154507/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨357, true, (405993/1000000)⟩, ⟨347, true, (111143/250000)⟩, ⟨69, true, (111539/250000)⟩, ⟨78, true, (436483/1000000)⟩, ⟨567, true, (219993/1000000)⟩, ⟨467, true, (14013/62500)⟩, ⟨67, true, (250483/1000000)⟩, ⟨789, true, (154507/1000000)⟩, ⟨578, true, (38851/125000)⟩, ⟨478, true, (58133/200000)⟩, ⟨136, true, (39213/200000)⟩, ⟨346, true, (31841/250000)⟩, ⟨689, true, (31567/200000)⟩, ⟨368, true, (93449/1000000)⟩, ⟨137, true, (51089/250000)⟩, ⟨157, true, (128671/1000000)⟩, ⟨358, true, (173407/1000000)⟩, ⟨359, true, (453817/1000000)⟩, ⟨357, false, (7169/15625)⟩, ⟨456, true, (131081/1000000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (743149/1000000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (743149/1000000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩, ⟨38, true, (25631629815799/100400000000000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 17, 19, 21, 26, 32, 42, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 39, [14, 45, 35], ⟨139, true, (97589/250000)⟩⟩, ⟨.polynomial 70, [48, 14, 35], ⟨378, true, (279449/1000000)⟩⟩, ⟨.polynomial 40, [43, 7, 41], ⟨146, true, (12819/31250)⟩⟩, ⟨.polynomial 41, [30, 12, 39], ⟨147, false, (16287/125000)⟩⟩, ⟨.polynomial 41, [45, 13, 40], ⟨148, true, (95333/200000)⟩⟩, ⟨.polynomial 42, [20, 9, 44], ⟨156, true, (6901/15625)⟩⟩, ⟨.polynomial 81, [42, 41, 13], ⟨189, true, (340507/1000000)⟩⟩, ⟨.polynomial 43, [2, 32], ⟨489, true, (294619/1000000)⟩⟩]
def state21 : List Endpoint := [⟨489, true, (294619/1000000)⟩, ⟨189, true, (340507/1000000)⟩, ⟨156, true, (6901/15625)⟩, ⟨148, true, (95333/200000)⟩, ⟨147, false, (16287/125000)⟩, ⟨146, true, (12819/31250)⟩, ⟨378, true, (279449/1000000)⟩, ⟨139, true, (97589/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,8, false⟩, [30, 42, 63, 14, 65, 6], ⟨368, true, (93451/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [40, 21, 11, 64, 41, 34], ⟨169, false, (312227/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [40, 7, 20, 21, 27, 52, 50], ⟨569, true, (273423/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [41, 52, 25, 12, 60, 55], ⟨157, true, (129/1000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [42, 53, 26, 13, 29, 54, 52], ⟨579, true, (8369/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 3,4, false⟩, [42, 7, 23, 61, 66, 65], ⟨346, true, (127713/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [32, 18, 61, 62, 44, 58, 10], ⟨146, false, (59723/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [42, 51, 24, 56, 68, 44, 31], ⟨357, false, (229243/500000)⟩⟩]
def state22 : List Endpoint := [⟨357, false, (229243/500000)⟩, ⟨146, false, (59723/125000)⟩, ⟨346, true, (127713/1000000)⟩, ⟨579, true, (8369/62500)⟩, ⟨157, true, (129/1000)⟩, ⟨569, true, (273423/1000000)⟩, ⟨169, false, (312227/1000000)⟩, ⟨368, true, (93451/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [43, 52, 25, 57, 8, 41], ⟨789, false, (195997/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 50, 52, 56, 61, 36, 59], ⟨457, true, (16269/125000)⟩⟩, ⟨.polynomial 73, [4, 65, 23], ⟨347, true, (444921/1000000)⟩⟩, ⟨.polynomial 49, [67, 65, 8], ⟨359, true, (459423/1000000)⟩⟩, ⟨.polynomial 74, [67, 11, 54], ⟨378, true, (279451/1000000)⟩⟩, ⟨.polynomial 50, [12, 67, 33], ⟨389, true, (172143/500000)⟩⟩, ⟨.polynomial 52, [10, 30, 58], ⟨158, true, (66601/125000)⟩⟩, ⟨.polynomial 54, [76, 2, 74, 23, 43], ⟨358, true, (34871/200000)⟩⟩]
def state23 : List Endpoint := [⟨358, true, (34871/200000)⟩, ⟨158, true, (66601/125000)⟩, ⟨389, true, (172143/500000)⟩, ⟨378, true, (279451/1000000)⟩, ⟨359, true, (459423/1000000)⟩, ⟨347, true, (444921/1000000)⟩, ⟨457, true, (16269/125000)⟩, ⟨789, false, (195997/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 82, [68, 17, 19, 64, 50], ⟨149, true, (171421/1000000)⟩⟩, ⟨.polynomial 83, [48, 32, 28, 79, 46], ⟨79, true, (21173/200000)⟩⟩, ⟨.polynomial 84, [29, 59, 0, 60, 9], ⟨67, true, (128671/500000)⟩⟩, ⟨.polynomial 12, [8, 63, 6, 68, 51], ⟨137, true, (20541/100000)⟩⟩, ⟨.polynomial 60, [85, 62, 83, 7, 50], ⟨368, true, (23363/250000)⟩⟩, ⟨.polynomial 77, [26, 9, 66, 82, 4, 77, 58], ⟨469, true, (155613/500000)⟩⟩, ⟨.polynomial 78, [64, 10, 37, 78, 63, 6, 14], ⟨689, true, (19987/125000)⟩⟩, ⟨.polynomial 62, [75, 2, 26, 79, 74, 41, 57], ⟨346, true, (128933/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (128933/1000000)⟩, ⟨689, true, (19987/125000)⟩, ⟨469, true, (155613/500000)⟩, ⟨368, true, (23363/250000)⟩, ⟨137, true, (20541/100000)⟩, ⟨67, true, (128671/500000)⟩, ⟨79, true, (21173/200000)⟩, ⟨149, true, (171421/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨346, true, (128933/1000000)⟩, ⟨689, true, (19987/125000)⟩, ⟨469, true, (155613/500000)⟩, ⟨368, true, (23363/250000)⟩, ⟨137, true, (20541/100000)⟩, ⟨67, true, (128671/500000)⟩, ⟨79, true, (21173/200000)⟩, ⟨149, true, (171421/1000000)⟩, ⟨358, true, (34871/200000)⟩, ⟨158, true, (66601/125000)⟩, ⟨389, true, (172143/500000)⟩, ⟨378, true, (279451/1000000)⟩, ⟨359, true, (459423/1000000)⟩, ⟨347, true, (444921/1000000)⟩, ⟨457, true, (16269/125000)⟩, ⟨357, false, (229243/500000)⟩, ⟨146, false, (59723/125000)⟩, ⟨579, true, (8369/62500)⟩, ⟨157, true, (129/1000)⟩, ⟨569, true, (273423/1000000)⟩, ⟨148, true, (95333/200000)⟩, ⟨139, true, (97589/250000)⟩, ⟨357, true, (405993/1000000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 27, 31, 32, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [43, 3, 39, 0, 20, 49, 27], ⟨136, true, (198229/1000000)⟩⟩, ⟨.polynomial 24, [44, 11, 40, 52, 21, 48, 32], ⟨478, true, (36529/125000)⟩⟩, ⟨.polynomial 79, [24, 22, 13, 48, 10, 45, 35], ⟨578, true, (158433/500000)⟩⟩, ⟨.polynomial 64, [40, 10, 4, 46, 39, 23, 19], ⟨789, true, (19659/125000)⟩⟩, ⟨.polynomial 85, [46, 17, 25, 18, 16, 47, 36], ⟨479, true, (82361/500000)⟩⟩, ⟨.polynomial 80, [41, 25, 0, 45, 7, 44, 33], ⟨467, true, (113377/500000)⟩⟩, ⟨.polynomial 66, [42, 15, 23, 46, 25, 45, 34], ⟨567, true, (27973/125000)⟩⟩, ⟨.polynomial 32, [12, 62, 44], ⟨78, true, (221671/500000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (221671/500000)⟩, ⟨567, true, (27973/125000)⟩, ⟨467, true, (113377/500000)⟩, ⟨479, true, (82361/500000)⟩, ⟨789, true, (19659/125000)⟩, ⟨578, true, (158433/500000)⟩, ⟨478, true, (36529/125000)⟩, ⟨136, true, (198229/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [13, 14, 44], ⟨69, true, (456207/1000000)⟩⟩, ⟨.polynomial 68, [9, 58, 3], ⟨347, true, (448687/1000000)⟩⟩, ⟨.polynomial 38, [60, 59, 3], ⟨357, true, (51223/125000)⟩⟩, ⟨.polynomial 70, [60, 14, 48], ⟨378, true, (69863/250000)⟩⟩, ⟨.polynomial 86, [15, 60, 13], ⟨389, true, (86587/250000)⟩⟩, ⟨.polynomial 40, [56, 7, 54], ⟨146, true, (206377/500000)⟩⟩, ⟨.polynomial 41, [44, 12, 53], ⟨147, false, (128729/1000000)⟩⟩, ⟨.polynomial 41, [58, 13, 54], ⟨148, true, (59779/125000)⟩⟩]
def state26 : List Endpoint := [⟨148, true, (59779/125000)⟩, ⟨147, false, (128729/1000000)⟩, ⟨146, true, (206377/500000)⟩, ⟨389, true, (86587/250000)⟩, ⟨378, true, (69863/250000)⟩, ⟨357, true, (51223/125000)⟩, ⟨347, true, (448687/1000000)⟩, ⟨69, true, (456207/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 71, [34, 13, 55], ⟨158, true, (269433/500000)⟩⟩, ⟨.polynomial 81, [56, 55, 13], ⟨189, true, (42909/125000)⟩⟩, ⟨.polynomial 43, [2, 46], ⟨489, true, (295587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [44, 56, 74, 24, 75, 33, 64], ⟨456, true, (65543/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [54, 21, 11, 75, 55, 48], ⟨169, false, (311777/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [54, 7, 20, 21, 33, 65, 63], ⟨569, true, (277363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 65, 26, 12, 34, 66, 64], ⟨579, true, (6727/50000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [38, 16, 72, 73, 56, 69, 8], ⟨146, false, (477219/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, false, (477219/1000000)⟩, ⟨579, true, (6727/50000)⟩, ⟨569, true, (277363/1000000)⟩, ⟨169, false, (311777/1000000)⟩, ⟨456, true, (65543/500000)⟩, ⟨489, true, (295587/1000000)⟩, ⟨189, true, (42909/125000)⟩, ⟨158, true, (269433/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [54, 63, 22, 67, 77, 56, 32], ⟨357, false, (229157/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [55, 64, 23, 68, 71, 8], ⟨157, true, (65007/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [56, 65, 24, 69, 33, 8], ⟨179, true, (23283/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [57, 66, 25, 70, 8, 55], ⟨789, false, (97911/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 64, 1, 69, 74, 8, 72], ⟨457, true, (130223/1000000)⟩⟩, ⟨.polynomial 49, [79, 77, 7], ⟨359, true, (463363/1000000)⟩⟩, ⟨.polynomial 1, [34, 77, 3], ⟨139, true, (195771/500000)⟩⟩, ⟨.polynomial 52, [5, 28, 70], ⟨158, true, (13497/25000)⟩⟩]
def state28 : List Endpoint := [⟨158, true, (13497/25000)⟩, ⟨139, true, (195771/500000)⟩, ⟨359, true, (463363/1000000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨789, false, (97911/500000)⟩, ⟨179, true, (23283/250000)⟩, ⟨157, true, (65007/500000)⟩, ⟨357, false, (229157/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨158, true, (13497/25000)⟩, ⟨139, true, (195771/500000)⟩, ⟨359, true, (463363/1000000)⟩, ⟨457, true, (130223/1000000)⟩, ⟨789, false, (97911/500000)⟩, ⟨179, true, (23283/250000)⟩, ⟨357, false, (229157/500000)⟩, ⟨146, false, (477219/1000000)⟩, ⟨579, true, (6727/50000)⟩, ⟨569, true, (277363/1000000)⟩, ⟨148, true, (59779/125000)⟩, ⟨146, true, (206377/500000)⟩, ⟨389, true, (86587/250000)⟩, ⟨378, true, (69863/250000)⟩, ⟨357, true, (51223/125000)⟩, ⟨347, true, (448687/1000000)⟩, ⟨78, true, (221671/500000)⟩, ⟨789, true, (19659/125000)⟩, ⟨136, true, (198229/1000000)⟩, ⟨368, true, (23363/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 16, 18, 19, 20, 21, 22, 24, 28, 31, 35, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 87, [37, 5, 33], ⟨169, true, (69783/250000)⟩⟩, ⟨.polynomial 4, [36, 6, 18], ⟨189, true, (85851/250000)⟩⟩, ⟨.polynomial 54, [51, 15, 50, 16, 22], ⟨358, true, (175051/1000000)⟩⟩, ⟨.polynomial 10, [45, 38, 42, 3, 30], ⟨157, true, (130197/1000000)⟩⟩, ⟨.polynomial 82, [46, 2, 14, 42, 30], ⟨149, true, (172503/1000000)⟩⟩, ⟨.polynomial 88, [44, 3, 0, 40, 32], ⟨179, true, (11669/125000)⟩⟩, ⟨.polynomial 83, [29, 23, 22, 56, 27], ⟨79, true, (26901/250000)⟩⟩, ⟨.polynomial 84, [23, 40, 0, 41, 11], ⟨67, true, (52331/200000)⟩⟩]
def state29 : List Endpoint := [⟨67, true, (52331/200000)⟩, ⟨79, true, (26901/250000)⟩, ⟨179, true, (11669/125000)⟩, ⟨149, true, (172503/1000000)⟩, ⟨157, true, (130197/1000000)⟩, ⟨358, true, (175051/1000000)⟩, ⟨189, true, (85851/250000)⟩, ⟨169, true, (69783/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 12, [23, 43, 21, 47, 32], ⟨137, true, (103239/500000)⟩⟩, ⟨.polynomial 77, [20, 11, 8, 58, 4, 55, 38], ⟨469, true, (39349/125000)⟩⟩, ⟨.polynomial 78, [44, 12, 27, 56, 43, 7, 16], ⟨689, true, (80729/500000)⟩⟩, ⟨.polynomial 62, [53, 30, 21, 57, 52, 29, 37], ⟨346, true, (129497/1000000)⟩⟩, ⟨.polynomial 22, [51, 31, 47, 0, 22, 57, 36], ⟨136, true, (99417/500000)⟩⟩, ⟨.polynomial 24, [52, 25, 48, 60, 23, 56, 41], ⟨478, true, (293003/1000000)⟩⟩, ⟨.polynomial 79, [28, 24, 27, 56, 11, 53, 44], ⟨578, true, (319931/1000000)⟩⟩, ⟨.polynomial 64, [49, 10, 4, 54, 48, 25, 22], ⟨789, true, (158279/1000000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (158279/1000000)⟩, ⟨578, true, (319931/1000000)⟩, ⟨478, true, (293003/1000000)⟩, ⟨136, true, (99417/500000)⟩, ⟨346, true, (129497/1000000)⟩, ⟨689, true, (80729/500000)⟩, ⟨469, true, (39349/125000)⟩, ⟨137, true, (103239/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 85, [54, 31, 17, 19, 18, 55, 45], ⟨479, true, (8291/50000)⟩⟩, ⟨.polynomial 80, [50, 27, 0, 53, 7, 52, 42], ⟨467, true, (114119/500000)⟩⟩, ⟨.polynomial 66, [51, 18, 26, 54, 27, 53, 43], ⟨567, true, (226557/1000000)⟩⟩, ⟨.polynomial 32, [11, 70, 53], ⟨78, true, (89531/200000)⟩⟩, ⟨.polynomial 33, [12, 13, 53], ⟨69, true, (462259/1000000)⟩⟩, ⟨.polynomial 68, [9, 66, 3], ⟨347, true, (90147/200000)⟩⟩, ⟨.polynomial 38, [68, 67, 3], ⟨357, true, (412557/1000000)⟩⟩, ⟨.polynomial 86, [42, 67, 12], ⟨389, true, (34791/100000)⟩⟩]
def state31 : List Endpoint := [⟨389, true, (34791/100000)⟩, ⟨357, true, (412557/1000000)⟩, ⟨347, true, (90147/200000)⟩, ⟨69, true, (462259/1000000)⟩, ⟨78, true, (89531/200000)⟩, ⟨567, true, (226557/1000000)⟩, ⟨467, true, (114119/500000)⟩, ⟨479, true, (8291/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 40, [63, 6, 61], ⟨146, true, (207119/500000)⟩⟩, ⟨.polynomial 41, [52, 11, 60], ⟨147, false, (63979/500000)⟩⟩, ⟨.polynomial 41, [65, 12, 61], ⟨148, true, (479003/1000000)⟩⟩, ⟨.polynomial 71, [23, 12, 62], ⟨158, true, (67891/125000)⟩⟩, ⟨.polynomial 81, [63, 22, 12], ⟨189, true, (344631/1000000)⟩⟩, ⟨.polynomial 43, [2, 54], ⟨489, true, (4626/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [52, 64, 81, 22, 82, 33, 71], ⟨456, true, (131099/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [62, 20, 10, 82, 63, 56], ⟨169, false, (77859/250000)⟩⟩]
def state32 : List Endpoint := [⟨169, false, (77859/250000)⟩, ⟨456, true, (131099/1000000)⟩, ⟨489, true, (4626/15625)⟩, ⟨189, true, (344631/1000000)⟩, ⟨158, true, (67891/125000)⟩, ⟨148, true, (479003/1000000)⟩, ⟨147, false, (63979/500000)⟩, ⟨146, true, (207119/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [62, 7, 19, 20, 34, 72, 70], ⟨569, true, (56003/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 72, 24, 11, 35, 73, 71], ⟨579, true, (67493/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [40, 15, 79, 80, 64, 76, 8], ⟨146, false, (238467/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [62, 70, 21, 74, 84, 64, 32], ⟨357, false, (458189/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [63, 71, 22, 75, 78, 8], ⟨157, true, (26157/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [64, 72, 23, 76, 32, 8], ⟨179, true, (46787/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [65, 73, 24, 77, 8, 63], ⟨789, false, (39147/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 72, 1, 76, 81, 8, 79], ⟨457, true, (65161/500000)⟩⟩]
def state33 : List Endpoint := [⟨457, true, (65161/500000)⟩, ⟨789, false, (39147/200000)⟩, ⟨179, true, (46787/500000)⟩, ⟨157, true, (26157/200000)⟩, ⟨357, false, (458189/1000000)⟩, ⟨146, false, (238467/500000)⟩, ⟨579, true, (67493/500000)⟩, ⟨569, true, (56003/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨457, true, (65161/500000)⟩, ⟨789, false, (39147/200000)⟩, ⟨179, true, (46787/500000)⟩, ⟨157, true, (26157/200000)⟩, ⟨357, false, (458189/1000000)⟩, ⟨146, false, (238467/500000)⟩, ⟨579, true, (67493/500000)⟩, ⟨569, true, (56003/200000)⟩, ⟨148, true, (479003/1000000)⟩, ⟨146, true, (207119/500000)⟩, ⟨389, true, (34791/100000)⟩, ⟨357, true, (412557/1000000)⟩, ⟨347, true, (90147/200000)⟩, ⟨78, true, (89531/200000)⟩, ⟨789, true, (158279/1000000)⟩, ⟨578, true, (319931/1000000)⟩, ⟨136, true, (99417/500000)⟩, ⟨137, true, (103239/500000)⟩, ⟨378, true, (69863/250000)⟩, ⟨368, true, (23363/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 13, 15, 16, 17, 18, 20, 24, 25, 27, 31, 53, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 49, [46, 44, 7], ⟨359, true, (93203/200000)⟩⟩, ⟨.polynomial 1, [18, 44, 3], ⟨139, true, (98263/250000)⟩⟩, ⟨.polynomial 52, [5, 17, 37], ⟨158, true, (135929/250000)⟩⟩, ⟨.polynomial 87, [40, 5, 36], ⟨169, true, (139787/500000)⟩⟩, ⟨.polynomial 4, [39, 6, 18], ⟨189, true, (344853/1000000)⟩⟩, ⟨.polynomial 54, [54, 23, 53, 16, 25], ⟨358, true, (4389/25000)⟩⟩, ⟨.polynomial 10, [48, 41, 45, 3, 33], ⟨157, true, (130891/1000000)⟩⟩, ⟨.polynomial 82, [49, 2, 15, 45, 33], ⟨149, true, (173043/1000000)⟩⟩]
def state34 : List Endpoint := [⟨149, true, (173043/1000000)⟩, ⟨157, true, (130891/1000000)⟩, ⟨358, true, (4389/25000)⟩, ⟨189, true, (344853/1000000)⟩, ⟨169, true, (139787/500000)⟩, ⟨158, true, (135929/250000)⟩, ⟨139, true, (98263/250000)⟩, ⟨359, true, (93203/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 88, [47, 3, 0, 43, 35], ⟨179, true, (5857/62500)⟩⟩, ⟨.polynomial 83, [32, 23, 22, 59, 30], ⟨79, true, (54267/500000)⟩⟩, ⟨.polynomial 84, [23, 43, 0, 44, 11], ⟨67, true, (264263/1000000)⟩⟩, ⟨.polynomial 12, [23, 46, 29, 50, 35], ⟨137, true, (207059/1000000)⟩⟩, ⟨.polynomial 77, [21, 11, 8, 61, 4, 58, 41], ⟨469, true, (79283/250000)⟩⟩, ⟨.polynomial 78, [47, 12, 27, 59, 46, 7, 17], ⟨689, true, (40587/250000)⟩⟩, ⟨.polynomial 62, [56, 33, 22, 60, 55, 30, 40], ⟨346, true, (25941/200000)⟩⟩, ⟨.polynomial 22, [54, 34, 50, 0, 23, 60, 39], ⟨136, true, (199111/1000000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (199111/1000000)⟩, ⟨346, true, (25941/200000)⟩, ⟨689, true, (40587/250000)⟩, ⟨469, true, (79283/250000)⟩, ⟨137, true, (207059/1000000)⟩, ⟨67, true, (264263/1000000)⟩, ⟨79, true, (54267/500000)⟩, ⟨179, true, (5857/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 24, [55, 26, 51, 63, 24, 59, 44], ⟨478, true, (293499/1000000)⟩⟩, ⟨.polynomial 79, [28, 25, 35, 59, 11, 56, 47], ⟨578, true, (321993/1000000)⟩⟩, ⟨.polynomial 64, [52, 10, 4, 57, 51, 26, 23], ⟨789, true, (158803/1000000)⟩⟩, ⟨.polynomial 85, [57, 31, 17, 19, 18, 58, 48], ⟨479, true, (166641/1000000)⟩⟩, ⟨.polynomial 80, [53, 28, 0, 56, 7, 55, 45], ⟨467, true, (114587/500000)⟩⟩, ⟨.polynomial 66, [54, 18, 27, 57, 28, 56, 46], ⟨567, true, (228207/1000000)⟩⟩, ⟨.polynomial 32, [11, 73, 56], ⟨78, true, (450263/1000000)⟩⟩, ⟨.polynomial 33, [12, 13, 56], ⟨69, true, (465797/1000000)⟩⟩]
def state36 : List Endpoint := [⟨69, true, (465797/1000000)⟩, ⟨78, true, (450263/1000000)⟩, ⟨567, true, (228207/1000000)⟩, ⟨467, true, (114587/500000)⟩, ⟨479, true, (166641/1000000)⟩, ⟨789, true, (158803/1000000)⟩, ⟨578, true, (321993/1000000)⟩, ⟨478, true, (293499/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 68, [9, 69, 3], ⟨347, true, (451879/1000000)⟩⟩, ⟨.polynomial 38, [71, 70, 3], ⟨357, true, (414207/1000000)⟩⟩, ⟨.polynomial 86, [45, 70, 12], ⟨389, true, (218/625)⟩⟩, ⟨.polynomial 40, [66, 6, 64], ⟨146, true, (207587/500000)⟩⟩, ⟨.polynomial 41, [55, 11, 63], ⟨147, false, (63731/500000)⟩⟩, ⟨.polynomial 41, [68, 12, 64], ⟨148, true, (479499/1000000)⟩⟩, ⟨.polynomial 71, [23, 12, 65], ⟨158, true, (136471/250000)⟩⟩, ⟨.polynomial 81, [66, 22, 12], ⟨189, true, (69103/200000)⟩⟩]
def state37 : List Endpoint := [⟨189, true, (69103/200000)⟩, ⟨158, true, (136471/250000)⟩, ⟨148, true, (479499/1000000)⟩, ⟨147, false, (63731/500000)⟩, ⟨146, true, (207587/500000)⟩, ⟨389, true, (218/625)⟩, ⟨357, true, (414207/1000000)⟩, ⟨347, true, (451879/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [2, 57], ⟨489, true, (296371/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [55, 67, 84, 22, 85, 33, 74], ⟨456, true, (32779/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [65, 20, 10, 85, 66, 59], ⟨169, false, (155621/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [65, 7, 19, 20, 34, 75, 73], ⟨569, true, (14089/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [66, 75, 24, 11, 35, 76, 74], ⟨579, true, (135287/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [41, 15, 82, 83, 67, 79, 8], ⟨146, false, (23837/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [65, 73, 21, 77, 87, 67, 32], ⟨357, false, (28631/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [66, 74, 22, 78, 81, 8], ⟨157, true, (131283/1000000)⟩⟩]
def state38 : List Endpoint := [⟨157, true, (131283/1000000)⟩, ⟨357, false, (28631/62500)⟩, ⟨146, false, (23837/50000)⟩, ⟨579, true, (135287/1000000)⟩, ⟨569, true, (14089/50000)⟩, ⟨169, false, (155621/500000)⟩, ⟨456, true, (32779/250000)⟩, ⟨489, true, (296371/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨157, true, (131283/1000000)⟩, ⟨357, false, (28631/62500)⟩, ⟨146, false, (23837/50000)⟩, ⟨579, true, (135287/1000000)⟩, ⟨569, true, (14089/50000)⟩, ⟨169, false, (155621/500000)⟩, ⟨456, true, (32779/250000)⟩, ⟨489, true, (296371/1000000)⟩, ⟨189, true, (69103/200000)⟩, ⟨148, true, (479499/1000000)⟩, ⟨146, true, (207587/500000)⟩, ⟨389, true, (218/625)⟩, ⟨357, true, (414207/1000000)⟩, ⟨347, true, (451879/1000000)⟩, ⟨78, true, (450263/1000000)⟩, ⟨789, true, (158803/1000000)⟩, ⟨578, true, (321993/1000000)⟩, ⟨478, true, (293499/1000000)⟩, ⟨136, true, (199111/1000000)⟩, ⟨137, true, (207059/1000000)⟩, ⟨149, true, (173043/1000000)⟩, ⟨378, true, (69863/250000)⟩, ⟨368, true, (23363/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 21, 22, 23, 24, 28, 32, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [30, 38, 17, 42, 20, 8], ⟨179, true, (93831/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [31, 39, 18, 43, 8, 29], ⟨789, false, (1223/6250)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 38, 1, 42, 47, 8, 45], ⟨457, true, (65191/500000)⟩⟩, ⟨.polynomial 49, [52, 50, 7], ⟨359, true, (23389/50000)⟩⟩, ⟨.polynomial 1, [23, 50, 3], ⟨139, true, (39389/100000)⟩⟩, ⟨.polynomial 52, [5, 21, 43], ⟨158, true, (136569/250000)⟩⟩, ⟨.polynomial 87, [46, 5, 42], ⟨169, true, (279831/1000000)⟩⟩, ⟨.polynomial 4, [45, 6, 22], ⟨189, true, (172817/500000)⟩⟩]
def state39 : List Endpoint := [⟨189, true, (172817/500000)⟩, ⟨169, true, (279831/1000000)⟩, ⟨158, true, (136569/250000)⟩, ⟨139, true, (39389/100000)⟩, ⟨359, true, (23389/50000)⟩, ⟨457, true, (65191/500000)⟩, ⟨789, false, (1223/6250)⟩, ⟨179, true, (93831/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 54, [60, 29, 59, 20, 31], ⟨358, true, (175863/1000000)⟩⟩, ⟨.polynomial 10, [54, 47, 51, 3, 39], ⟨157, true, (65677/500000)⟩⟩, ⟨.polynomial 82, [55, 2, 19, 51, 39], ⟨149, true, (86673/500000)⟩⟩, ⟨.polynomial 88, [53, 3, 0, 49, 41], ⟨179, true, (23477/250000)⟩⟩, ⟨.polynomial 83, [38, 27, 26, 65, 36], ⟨79, true, (54539/500000)⟩⟩, ⟨.polynomial 84, [27, 49, 0, 50, 11], ⟨67, true, (53167/200000)⟩⟩, ⟨.polynomial 12, [27, 52, 35, 56, 41], ⟨137, true, (207383/1000000)⟩⟩, ⟨.polynomial 77, [25, 11, 8, 67, 4, 64, 47], ⟨469, true, (318651/1000000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (318651/1000000)⟩, ⟨137, true, (207383/1000000)⟩, ⟨67, true, (53167/200000)⟩, ⟨79, true, (54539/500000)⟩, ⟨179, true, (23477/250000)⟩, ⟨149, true, (86673/500000)⟩, ⟨157, true, (65677/500000)⟩, ⟨358, true, (175863/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [53, 12, 31, 65, 52, 7, 17], ⟨689, true, (162907/1000000)⟩⟩, ⟨.polynomial 62, [62, 39, 26, 66, 61, 35, 46], ⟨346, true, (129821/1000000)⟩⟩, ⟨.polynomial 22, [60, 40, 56, 0, 27, 66, 45], ⟨136, true, (39857/200000)⟩⟩, ⟨.polynomial 24, [61, 30, 57, 69, 28, 65, 50], ⟨478, true, (146897/500000)⟩⟩, ⟨.polynomial 79, [32, 29, 41, 65, 11, 62, 53], ⟨578, true, (323241/1000000)⟩⟩, ⟨.polynomial 64, [58, 10, 4, 63, 57, 30, 23], ⟨789, true, (39783/250000)⟩⟩, ⟨.polynomial 85, [63, 35, 17, 19, 18, 64, 54], ⟨479, true, (83567/500000)⟩⟩, ⟨.polynomial 80, [59, 32, 0, 62, 7, 61, 51], ⟨467, true, (229771/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (229771/1000000)⟩, ⟨479, true, (83567/500000)⟩, ⟨789, true, (39783/250000)⟩, ⟨578, true, (323241/1000000)⟩, ⟨478, true, (146897/500000)⟩, ⟨136, true, (39857/200000)⟩, ⟨346, true, (129821/1000000)⟩, ⟨689, true, (162907/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 66, [60, 18, 27, 63, 28, 62, 52], ⟨567, true, (229309/1000000)⟩⟩, ⟨.polynomial 32, [11, 79, 62], ⟨78, true, (90367/200000)⟩⟩, ⟨.polynomial 33, [12, 13, 62], ⟨69, true, (467913/1000000)⟩⟩, ⟨.polynomial 68, [9, 75, 3], ⟨347, true, (28287/62500)⟩⟩, ⟨.polynomial 38, [77, 76, 3], ⟨357, true, (415309/1000000)⟩⟩, ⟨.polynomial 86, [51, 76, 12], ⟨389, true, (349359/1000000)⟩⟩, ⟨.polynomial 40, [72, 6, 70], ⟨146, true, (415771/1000000)⟩⟩, ⟨.polynomial 41, [61, 11, 69], ⟨147, false, (127167/1000000)⟩⟩]
def state42 : List Endpoint := [⟨147, false, (127167/1000000)⟩, ⟨146, true, (415771/1000000)⟩, ⟨389, true, (349359/1000000)⟩, ⟨357, true, (415309/1000000)⟩, ⟨347, true, (28287/62500)⟩, ⟨69, true, (467913/1000000)⟩, ⟨78, true, (90367/200000)⟩, ⟨567, true, (229309/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 41, [74, 12, 70], ⟨148, true, (239897/500000)⟩⟩, ⟨.polynomial 71, [23, 12, 71], ⟨158, true, (109519/200000)⟩⟩, ⟨.polynomial 81, [72, 22, 12], ⟨189, true, (8651/25000)⟩⟩, ⟨.polynomial 43, [2, 63], ⟨489, true, (296553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [61, 73, 90, 22, 91, 33, 80], ⟨456, true, (65563/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [71, 20, 10, 91, 72, 65], ⟨169, false, (3889/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [71, 7, 19, 20, 34, 81, 79], ⟨569, true, (141473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [72, 81, 24, 11, 35, 82, 80], ⟨579, true, (135487/1000000)⟩⟩]
def state43 : List Endpoint := [⟨579, true, (135487/1000000)⟩, ⟨569, true, (141473/500000)⟩, ⟨169, false, (3889/12500)⟩, ⟨456, true, (65563/500000)⟩, ⟨489, true, (296553/1000000)⟩, ⟨189, true, (8651/25000)⟩, ⟨158, true, (109519/200000)⟩, ⟨148, true, (239897/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨579, true, (135487/1000000)⟩, ⟨569, true, (141473/500000)⟩, ⟨169, false, (3889/12500)⟩, ⟨456, true, (65563/500000)⟩, ⟨489, true, (296553/1000000)⟩, ⟨189, true, (8651/25000)⟩, ⟨158, true, (109519/200000)⟩, ⟨148, true, (239897/500000)⟩, ⟨147, false, (127167/1000000)⟩, ⟨146, true, (415771/1000000)⟩, ⟨389, true, (349359/1000000)⟩, ⟨357, true, (415309/1000000)⟩, ⟨347, true, (28287/62500)⟩, ⟨78, true, (90367/200000)⟩, ⟨567, true, (229309/1000000)⟩, ⟨789, true, (39783/250000)⟩, ⟨578, true, (323241/1000000)⟩, ⟨478, true, (146897/500000)⟩, ⟨136, true, (39857/200000)⟩, ⟨137, true, (207383/1000000)⟩, ⟨149, true, (86673/500000)⟩, ⟨358, true, (175863/1000000)⟩, ⟨357, false, (28631/62500)⟩, ⟨378, true, (69863/250000)⟩, ⟨368, true, (23363/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨278, false, (141959/250000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨27, true, (126347/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨279, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 21, 25, 29, 31, 41, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [22, 14, 50, 51, 35, 47, 8], ⟨146, false, (47661/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [33, 41, 18, 45, 55, 35, 22], ⟨357, false, (229021/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [34, 42, 19, 46, 49, 8], ⟨157, true, (131593/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [35, 43, 20, 47, 23, 8], ⟨179, true, (93981/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 8,9, true⟩, [36, 44, 21, 48, 8, 34], ⟨789, false, (195647/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 43, 1, 47, 52, 8, 50], ⟨457, true, (65209/500000)⟩⟩, ⟨.polynomial 49, [57, 55, 7], ⟨359, true, (234473/500000)⟩⟩, ⟨.polynomial 1, [26, 55, 3], ⟨139, true, (98591/250000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (98591/250000)⟩, ⟨359, true, (234473/500000)⟩, ⟨457, true, (65209/500000)⟩, ⟨789, false, (195647/1000000)⟩, ⟨179, true, (93981/1000000)⟩, ⟨157, true, (131593/1000000)⟩, ⟨357, false, (229021/500000)⟩, ⟨146, false, (47661/100000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 52, [5, 24, 48], ⟨158, true, (273917/500000)⟩⟩, ⟨.polynomial 87, [51, 5, 47], ⟨169, true, (279981/1000000)⟩⟩, ⟨.polynomial 4, [50, 6, 25], ⟨189, true, (346113/1000000)⟩⟩, ⟨.polynomial 54, [65, 34, 64, 22, 36], ⟨358, true, (35213/200000)⟩⟩, ⟨.polynomial 10, [59, 52, 56, 3, 44], ⟨157, true, (32909/250000)⟩⟩, ⟨.polynomial 82, [60, 2, 20, 56, 44], ⟨149, true, (17353/100000)⟩⟩, ⟨.polynomial 88, [58, 3, 0, 54, 46], ⟨179, true, (23507/250000)⟩⟩, ⟨.polynomial 83, [43, 30, 28, 70, 41], ⟨79, true, (109409/1000000)⟩⟩]
def state45 : List Endpoint := [⟨79, true, (109409/1000000)⟩, ⟨179, true, (23507/250000)⟩, ⟨149, true, (17353/100000)⟩, ⟨157, true, (32909/250000)⟩, ⟨358, true, (35213/200000)⟩, ⟨189, true, (346113/1000000)⟩, ⟨169, true, (279981/1000000)⟩, ⟨158, true, (273917/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 84, [29, 54, 0, 55, 11], ⟨67, true, (53357/200000)⟩⟩, ⟨.polynomial 12, [29, 57, 40, 61, 46], ⟨137, true, (41517/200000)⟩⟩, ⟨.polynomial 77, [27, 11, 8, 72, 4, 69, 52], ⟨469, true, (159819/500000)⟩⟩, ⟨.polynomial 78, [58, 12, 34, 70, 57, 7, 17], ⟨689, true, (163271/1000000)⟩⟩, ⟨.polynomial 62, [67, 44, 27, 71, 66, 38, 51], ⟨346, true, (32473/250000)⟩⟩, ⟨.polynomial 22, [65, 45, 61, 0, 28, 71, 50], ⟨136, true, (199389/1000000)⟩⟩, ⟨.polynomial 24, [66, 32, 62, 74, 29, 70, 55], ⟨478, true, (11759/40000)⟩⟩, ⟨.polynomial 79, [34, 30, 46, 70, 11, 67, 58], ⟨578, true, (324057/1000000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (324057/1000000)⟩, ⟨478, true, (11759/40000)⟩, ⟨136, true, (199389/1000000)⟩, ⟨346, true, (32473/250000)⟩, ⟨689, true, (163271/1000000)⟩, ⟨469, true, (159819/500000)⟩, ⟨137, true, (41517/200000)⟩, ⟨67, true, (53357/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 64, [63, 10, 4, 68, 62, 31, 23], ⟨789, true, (7967/50000)⟩⟩, ⟨.polynomial 85, [68, 37, 17, 19, 18, 69, 59], ⟨479, true, (2093/12500)⟩⟩, ⟨.polynomial 80, [64, 33, 0, 67, 7, 66, 56], ⟨467, true, (230149/1000000)⟩⟩, ⟨.polynomial 66, [65, 18, 27, 68, 28, 67, 57], ⟨567, true, (46001/200000)⟩⟩, ⟨.polynomial 33, [11, 12, 66], ⟨69, true, (234597/500000)⟩⟩, ⟨.polynomial 68, [8, 79, 2], ⟨347, true, (453041/1000000)⟩⟩, ⟨.polynomial 38, [81, 80, 2], ⟨357, true, (83201/200000)⟩⟩, ⟨.polynomial 86, [55, 80, 11], ⟨389, true, (349723/1000000)⟩⟩]
def state47 : List Endpoint := [⟨389, true, (349723/1000000)⟩, ⟨357, true, (83201/200000)⟩, ⟨347, true, (453041/1000000)⟩, ⟨69, true, (234597/500000)⟩, ⟨567, true, (46001/200000)⟩, ⟨467, true, (230149/1000000)⟩, ⟨479, true, (2093/12500)⟩, ⟨789, true, (7967/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨389, true, (349723/1000000)⟩, ⟨357, true, (83201/200000)⟩, ⟨347, true, (453041/1000000)⟩, ⟨69, true, (234597/500000)⟩, ⟨567, true, (46001/200000)⟩, ⟨467, true, (230149/1000000)⟩, ⟨789, true, (7967/50000)⟩, ⟨578, true, (324057/1000000)⟩, ⟨478, true, (11759/40000)⟩, ⟨136, true, (199389/1000000)⟩, ⟨346, true, (32473/250000)⟩, ⟨689, true, (163271/1000000)⟩, ⟨137, true, (41517/200000)⟩, ⟨67, true, (53357/200000)⟩, ⟨179, true, (23507/250000)⟩, ⟨149, true, (17353/100000)⟩, ⟨157, true, (32909/250000)⟩, ⟨358, true, (35213/200000)⟩, ⟨359, true, (234473/500000)⟩, ⟨457, true, (65209/500000)⟩, ⟨357, false, (229021/500000)⟩, ⟨378, true, (69863/250000)⟩, ⟨368, true, (23363/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨78, false, (532159/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨89, false, (663169422411/803200000000)⟩, ⟨19, false, (10562463703869/50200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨45, true, (2737850857/10000000000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 25, 26, 30, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [40, 5, 38], ⟨146, true, (416149/1000000)⟩⟩, ⟨.polynomial 41, [29, 9, 37], ⟨147, false, (63493/500000)⟩⟩, ⟨.polynomial 41, [42, 10, 38], ⟨148, true, (19199/40000)⟩⟩, ⟨.polynomial 71, [19, 10, 39], ⟨158, true, (548693/1000000)⟩⟩, ⟨.polynomial 81, [40, 18, 10], ⟨189, true, (5412/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [29, 40, 56, 18, 57, 24, 47], ⟨456, true, (131133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 1,9, false⟩, [38, 17, 9, 57, 39, 32], ⟨169, false, (972/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [38, 6, 16, 17, 25, 48, 46], ⟨569, true, (28371/100000)⟩⟩]
def state48 : List Endpoint := [⟨569, true, (28371/100000)⟩, ⟨169, false, (972/3125)⟩, ⟨456, true, (131133/1000000)⟩, ⟨189, true, (5412/15625)⟩, ⟨158, true, (548693/1000000)⟩, ⟨148, true, (19199/40000)⟩, ⟨147, false, (63493/500000)⟩, ⟨146, true, (416149/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 48, 20, 10, 26, 49, 47], ⟨579, true, (135619/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [29, 13, 55, 56, 40, 52, 7], ⟨146, false, (476533/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [38, 46, 18, 50, 60, 40, 27], ⟨357, false, (91601/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,1, false⟩, [39, 47, 19, 51, 54, 7], ⟨157, true, (8237/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [40, 48, 20, 52, 27, 7], ⟨179, true, (47037/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 47, 0, 51, 56, 7, 54], ⟨457, true, (130441/1000000)⟩⟩, ⟨.polynomial 49, [61, 59, 6], ⟨359, true, (46971/100000)⟩⟩, ⟨.polynomial 1, [27, 59, 2], ⟨139, true, (394659/1000000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (394659/1000000)⟩, ⟨359, true, (46971/100000)⟩, ⟨457, true, (130441/1000000)⟩, ⟨179, true, (47037/500000)⟩, ⟨157, true, (8237/62500)⟩, ⟨357, false, (91601/200000)⟩, ⟨146, false, (476533/1000000)⟩, ⟨579, true, (135619/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 52, [4, 23, 52], ⟨158, true, (548849/1000000)⟩⟩, ⟨.polynomial 87, [55, 4, 51], ⟨169, true, (140037/500000)⟩⟩, ⟨.polynomial 4, [54, 5, 24], ⟨189, true, (173207/500000)⟩⟩, ⟨.polynomial 54, [69, 40, 68, 20, 42], ⟨358, true, (176193/1000000)⟩⟩, ⟨.polynomial 82, [63, 1, 17, 59, 47], ⟨149, true, (34729/200000)⟩⟩, ⟨.polynomial 88, [61, 2, 0, 57, 49], ⟨179, true, (94103/1000000)⟩⟩, ⟨.polynomial 77, [21, 7, 4, 72, 1, 69, 52], ⟨469, true, (80069/250000)⟩⟩, ⟨.polynomial 78, [58, 8, 29, 70, 57, 3, 12], ⟨689, true, (40877/250000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (40877/250000)⟩, ⟨469, true, (80069/250000)⟩, ⟨179, true, (94103/1000000)⟩, ⟨149, true, (34729/200000)⟩, ⟨358, true, (176193/1000000)⟩, ⟨189, true, (173207/500000)⟩, ⟨169, true, (140037/500000)⟩, ⟨158, true, (548849/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨689, true, (40877/250000)⟩, ⟨469, true, (80069/250000)⟩, ⟨179, true, (94103/1000000)⟩, ⟨149, true, (34729/200000)⟩, ⟨358, true, (176193/1000000)⟩, ⟨158, true, (548849/1000000)⟩, ⟨139, true, (394659/1000000)⟩, ⟨359, true, (46971/100000)⟩, ⟨457, true, (130441/1000000)⟩, ⟨357, false, (91601/200000)⟩, ⟨146, false, (476533/1000000)⟩, ⟨579, true, (135619/1000000)⟩, ⟨569, true, (28371/100000)⟩, ⟨148, true, (19199/40000)⟩, ⟨389, true, (349723/1000000)⟩, ⟨347, true, (453041/1000000)⟩, ⟨136, true, (199389/1000000)⟩, ⟨378, true, (69863/250000)⟩, ⟨368, true, (23363/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨478, false, (327961/1000000)⟩, ⟨189, false, (49228889313635787/126002000000000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨135, false, (819009/1000000)⟩, ⟨134, false, (820349505369/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 15, 16, 21, 24, 26, 33, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 62, [36, 18, 13, 40, 35, 16, 22], ⟨346, true, (25987/200000)⟩⟩, ⟨.polynomial 22, [34, 19, 30, 0, 14, 40, 21], ⟨136, true, (49863/250000)⟩⟩, ⟨.polynomial 24, [35, 16, 31, 43, 15, 39, 26], ⟨478, true, (294091/1000000)⟩⟩, ⟨.polynomial 64, [31, 6, 3, 36, 30, 16, 13], ⟨789, true, (15947/100000)⟩⟩, ⟨.polynomial 85, [36, 19, 10, 12, 11, 37, 29], ⟨479, true, (41909/250000)⟩⟩, ⟨.polynomial 80, [32, 18, 0, 35, 6, 34, 26], ⟨467, true, (23039/100000)⟩⟩, ⟨.polynomial 66, [33, 11, 17, 36, 18, 35, 27], ⟨567, true, (11523/50000)⟩⟩, ⟨.polynomial 38, [47, 46, 0], ⟨357, true, (20823/50000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (20823/50000)⟩, ⟨567, true, (11523/50000)⟩, ⟨467, true, (23039/100000)⟩, ⟨479, true, (41909/250000)⟩, ⟨789, true, (15947/100000)⟩, ⟨478, true, (294091/1000000)⟩, ⟨136, true, (49863/250000)⟩, ⟨346, true, (25987/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 86, [26, 46, 8], ⟨389, true, (8749/25000)⟩⟩, ⟨.polynomial 40, [42, 3, 40], ⟨146, true, (41639/100000)⟩⟩, ⟨.polynomial 41, [33, 7, 39], ⟨147, false, (12687/100000)⟩⟩, ⟨.polynomial 41, [44, 8, 40], ⟨148, true, (480091/1000000)⟩⟩, ⟨.polynomial 81, [41, 14, 8], ⟨189, true, (346573/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [39, 3, 11, 12, 20, 47, 45], ⟨569, true, (284209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,1, true⟩, [23, 7, 53, 54, 40, 50, 3], ⟨146, false, (476481/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [38, 44, 12, 48, 58, 40, 19], ⟨357, false, (228991/500000)⟩⟩]
def state52 : List Endpoint := [⟨357, false, (228991/500000)⟩, ⟨146, false, (476481/1000000)⟩, ⟨569, true, (284209/1000000)⟩, ⟨189, true, (346573/1000000)⟩, ⟨148, true, (480091/1000000)⟩, ⟨147, false, (12687/100000)⟩, ⟨146, true, (41639/100000)⟩, ⟨389, true, (8749/25000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨357, false, (228991/500000)⟩, ⟨146, false, (476481/1000000)⟩, ⟨569, true, (284209/1000000)⟩, ⟨189, true, (346573/1000000)⟩, ⟨148, true, (480091/1000000)⟩, ⟨389, true, (8749/25000)⟩, ⟨357, true, (20823/50000)⟩, ⟨789, true, (15947/100000)⟩, ⟨478, true, (294091/1000000)⟩, ⟨149, true, (34729/200000)⟩, ⟨378, true, (69863/250000)⟩, ⟨347, false, (506641/1000000)⟩, ⟨158, false, (308958163991613/502000000000000)⟩, ⟨148, false, (12900399431727/25100000000000)⟩, ⟨139, false, (27455601251967/62750000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (179650494631/1000000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨349, true, (69517178924617/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (180991/1000000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 7, 8, 12, 13, 19, 33, 35, 38, 39, 40, 43, 44, 45, 48, 49, 52, 53, 54, 56, 57, 58, 59] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [13, 17, 8, 19, 9, 3], ⟨179, true, (23533/250000)⟩⟩, ⟨.polynomial 49, [24, 23, 3], ⟨359, true, (470209/1000000)⟩⟩, ⟨.polynomial 4, [19, 1, 9], ⟨189, true, (173301/500000)⟩⟩, ⟨.polynomial 54, [29, 13, 28, 9, 14], ⟨358, true, (44069/250000)⟩⟩, ⟨.polynomial 82, [24, 1, 8, 22, 16], ⟨149, true, (86859/500000)⟩⟩, ⟨.polynomial 88, [24, 2, 0, 22, 18], ⟨179, true, (1883/20000)⟩⟩, ⟨.polynomial 78, [22, 4, 13, 29, 21, 2, 6], ⟨689, true, (163661/1000000)⟩⟩, ⟨.polynomial 24, [26, 12, 24, 31, 11, 28, 21], ⟨478, true, (147083/500000)⟩⟩]
def state53 : List Endpoint := [⟨478, true, (147083/500000)⟩, ⟨689, true, (163661/1000000)⟩, ⟨179, true, (1883/20000)⟩, ⟨149, true, (86859/500000)⟩, ⟨358, true, (44069/250000)⟩, ⟨189, true, (173301/500000)⟩, ⟨359, true, (470209/1000000)⟩, ⟨179, true, (23533/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [24, 3, 1, 27, 23, 12, 9], ⟨789, true, (79777/500000)⟩⟩, ⟨.polynomial 81, [26, 3, 0], ⟨189, true, (21669/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,9, true⟩, [23, 27, 2, 29, 5, 0], ⟨179, true, (94169/1000000)⟩⟩]
def state54 : List Endpoint := [⟨179, true, (94169/1000000)⟩, ⟨189, true, (21669/62500)⟩, ⟨789, true, (79777/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[11]), ((-21/250),[])]
namespace CoordinateRelation1
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation1
def factor1 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation2
def rel : Relation := Relation.quad (3,8,9,7) [6] true
end CoordinateRelation2
def factor2 : Polynomial := [(1,[2, 11]), (-1,[2, 9]), (1,[10, 13]), (-1,[8, 13]), (-1,[11, 12]), (1,[9, 12]), ((-449/1000),[])]
def factor3 : Polynomial := [(1,[5]),(-1,[3])]
def factor4 : Polynomial := [(1,[2]),(-1,[4])]
def factor5 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-94169/1000000),[])]
def factor12 : Polynomial := [(-1,[2]), ((819009/1000000),[])]
def factor13 : Polynomial := [(1,[7]), ((-330149/1000000),[])]
def factor14 : Polynomial := [(-1,[9]), ((364889/500000),[])]
def factor15 : Polynomial := [(1,[11]), ((-153259841/502000000),[])]
def factor16 : Polynomial := [(-1,[13]), (1,[])]
def factor17 : Polynomial := [(-1,[3]), ((819009/1000000),[])]
def factor18 : Polynomial := [(1,[8]), ((-143737/500000),[])]
def factor19 : Polynomial := [(-1,[4]), ((819009/1000000),[])]
def factor20 : Polynomial := [(-1,[5]), ((206057/250000),[])]
def factor21 : Polynomial := [(-1,[10]), (1,[])]
def factor22 : Polynomial := [(-1,[6]), ((145213/200000),[])]
def factor23 : Polynomial := [(-1,[8]), ((78613/200000),[])]
def factor24 : Polynomial := [(-1,[7]), ((87887/200000),[])]
def factor25 : Polynomial := [(1,[6]), ((-150599/250000),[])]
def factor26 : Polynomial := [(-1,[12]), ((76729191/251000000),[])]
def factor27 : Polynomial := [(1,[9]), ((-659843/1000000),[])]
def factor28 : Polynomial := [(1,[10]), ((-95217/100000),[])]
def factor29 : Polynomial := [(1,[12]), ((-9071/40000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29], [(1,[12, 13]), (17,[12, 14]), (17,[12, 15]), (23,[12, 16]), (53,[17, 18]), (23,[19, 13]), (7,[20, 18]), (75,[20, 21]), (62,[22, 14]), (62,[13, 23]), (25,[22, 15]), (25,[24, 21]), (61,[25, 16]), (61,[24, 26]), (100,[18, 15]), (100,[27, 21]), (40,[23, 16]), (40,[27, 26]), (7,[28, 16]), (2,[15, 29]), (14,[0, 26]), (2,[1]), (14,[2]), (15,[3]), (8,[4]), (23,[5]), (23,[6]), (53,[7]), (74,[8]), (25,[9]), (37,[10]), (14,[11])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state54, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_bounds.overlap_rational.2.1
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation1.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation1.rel.index facts true).getD [] = (CoordinateRelation1.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation1.rel.terms) hs (by decide +kernel) hr
    unfold factor1
    norm_num [CoordinateRelation1.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] true (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation2.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation2.rel.index facts true).getD [] = (CoordinateRelation2.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation2.rel.terms) hs (by decide +kernel) hr
    unfold factor2
    norm_num [CoordinateRelation2.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (94169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((94169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (819009/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (330149/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (364889/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (153259841/502000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (819009/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (143737/500000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (819009/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (206057/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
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
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (145213/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (78613/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (87887/200000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (150599/250000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (76729191/251000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (659843/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (95217/100000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (9071/40000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  exact weighted_false p hbox hs hstate54


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(76729191/251000000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(153259841/502000000),false⟩)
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
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpplh
