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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpmpp

/-! The scalar contradiction of the CR/SH route BoundsRppmpmmpmppl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmppl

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

def splitBox : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((56483/125000),(156699/200000)), ((43301/200000),(275721/500000)), ((43301/200000),(275721/500000)), ((56483/125000),(156699/200000)), ((163501/200000),1), ((31/251),(243939/500000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((312196180343/31375000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4299334723279/50200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-33152225482481/251000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((14071127829/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-33032571/1575025000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4299334723279/50200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((312196180343/31375000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-215600255947/12550000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6576990867561/62750000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((15407/1000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-238126304997/5020000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((1137551965737/12550000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1137551965737/12550000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-238126304997/5020000000000))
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

def seeds : List Endpoint := [⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (166001407571509/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (7402159407617/62750000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (26167192738237/50200000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,7,8) false (103881183003/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((103881183003/200000000000))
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
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((166001407571509/251000000000000))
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
    floor_seed hs (5,8,9) false (7402159407617/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-7402159407617/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,9) true (26167192738237/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-26167192738237/50200000000000))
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
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-10941370051/63001000000))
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
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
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
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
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
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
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
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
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
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 77, 84, 79, 22], ⟨13, true, (114609/1000000)⟩⟩, ⟨.polynomial 1, [88, 56, 0, 68, 22], ⟨123, true, (116803/1000000)⟩⟩, ⟨.polynomial 2, [58, 50, 55, 53, 9], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 3, [54, 47, 53, 50, 8], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [88, 55, 81, 2, 14], ⟨13, true, (117543/1000000)⟩⟩, ⟨.polynomial 5, [60, 36, 52, 46, 11], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [61, 33, 54, 41, 8], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [88, 49, 75, 73, 15], ⟨38, true, (4231/40000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (117543/1000000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (116803/1000000)⟩, ⟨13, true, (114609/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [79, 33, 76, 36, 23], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [70, 39, 66, 47, 18], ⟨489, true, (118047/1000000)⟩⟩, ⟨.polynomial 10, [90, 35, 82, 67, 24], ⟨129, true, (4231/40000)⟩⟩, ⟨.polynomial 11, [86, 1, 79, 48, 29], ⟨589, true, (29519/250000)⟩⟩, ⟨.polynomial 12, [70, 54, 69, 55, 24], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [56, 98, 71, 92, 78, 89, 29], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 14, [42, 100, 85, 77, 87, 76, 25], ⟨16, true, (13943/100000)⟩⟩, ⟨.polynomial 15, [65, 75, 59, 79, 64, 77, 28], ⟨569, true, (137237/1000000)⟩⟩]
def state1 : List Endpoint := [⟨569, true, (137237/1000000)⟩, ⟨16, true, (13943/100000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (29519/250000)⟩, ⟨129, true, (4231/40000)⟩, ⟨489, true, (118047/1000000)⟩, ⟨689, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [94, 9, 55, 11, 92, 71, 22], ⟨47, true, (109919/1000000)⟩⟩, ⟨.polynomial 17, [81, 13, 57, 15, 79, 68, 24], ⟨256, true, (109841/1000000)⟩⟩, ⟨.polynomial 18, [54, 61, 47, 70, 53, 62, 22], ⟨467, true, (31743/250000)⟩⟩, ⟨.polynomial 19, [54, 61, 46, 71, 53, 62, 23], ⟨478, true, (157291/1000000)⟩⟩, ⟨.polynomial 20, [53, 63, 49, 69, 52, 64, 24], ⟨567, true, (53059/500000)⟩⟩, ⟨.polynomial 21, [44, 94, 90, 49, 91, 48, 21], ⟨67, true, (51301/500000)⟩⟩, ⟨.polynomial 22, [89, 51, 85, 68, 20, 3, 29], ⟨267, true, (103399/1000000)⟩⟩, ⟨.polynomial 23, [108, 10, 99, 80, 105, 11, 37], ⟨257, true, (110083/1000000)⟩⟩]
def state2 : List Endpoint := [⟨257, true, (110083/1000000)⟩, ⟨267, true, (103399/1000000)⟩, ⟨67, true, (51301/500000)⟩, ⟨567, true, (53059/500000)⟩, ⟨478, true, (157291/1000000)⟩, ⟨467, true, (31743/250000)⟩, ⟨256, true, (109841/1000000)⟩, ⟨47, true, (109919/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 95, 52], ⟨18, true, (32543/100000)⟩⟩, ⟨.polynomial 25, [3, 96, 49], ⟨78, true, (144301/500000)⟩⟩, ⟨.polynomial 26, [4, 95, 49], ⟨69, true, (144301/500000)⟩⟩, ⟨.polynomial 27, [13, 85, 70], ⟨239, true, (32543/100000)⟩⟩, ⟨.polynomial 28, [5, 87, 52], ⟨278, true, (289399/1000000)⟩⟩, ⟨.polynomial 29, [6, 87, 52], ⟨269, true, (289399/1000000)⟩⟩, ⟨.polynomial 30, [84, 76, 11], ⟨347, true, (78243/250000)⟩⟩, ⟨.polynomial 31, [81, 77, 10], ⟨357, true, (146059/500000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (146059/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨269, true, (289399/1000000)⟩, ⟨278, true, (289399/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (144301/500000)⟩, ⟨78, true, (144301/500000)⟩, ⟨18, true, (32543/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [82, 76, 16], ⟨359, true, (323237/1000000)⟩⟩, ⟨.polynomial 33, [29, 78, 61], ⟨138, true, (306173/1000000)⟩⟩, ⟨.polynomial 34, [27, 77, 60], ⟨139, true, (306173/1000000)⟩⟩, ⟨.polynomial 35, [80, 79, 26], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 36, [71, 17, 65], ⟨146, true, (78243/250000)⟩⟩, ⟨.polynomial 37, [72, 17, 64], ⟨148, true, (343291/1000000)⟩⟩, ⟨.polynomial 38, [70, 17, 67], ⟨156, true, (146059/500000)⟩⟩, ⟨.polynomial 39, [66, 65, 26], ⟨189, true, (306173/1000000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (306173/1000000)⟩, ⟨156, true, (146059/500000)⟩, ⟨148, true, (343291/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (323237/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨189, true, (306173/1000000)⟩, ⟨156, true, (146059/500000)⟩, ⟨148, true, (343291/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (323237/1000000)⟩, ⟨357, true, (146059/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨269, true, (289399/1000000)⟩, ⟨278, true, (289399/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (144301/500000)⟩, ⟨78, true, (144301/500000)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (110083/1000000)⟩, ⟨67, true, (51301/500000)⟩, ⟨467, true, (31743/250000)⟩, ⟨256, true, (109841/1000000)⟩, ⟨47, true, (109919/1000000)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨129, true, (4231/40000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 25, 27, 29, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56, 57, 59, 60, 63, 64, 66, 67, 68, 69, 71, 72, 75, 77, 78, 81, 83, 84, 85, 86, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 103, 104, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [77], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 41, [86], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 42, [66], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [48, 58, 85, 23, 86, 59, 56], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [47, 0, 83, 88, 94, 23, 14], ⟨267, true, (123047/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [47, 56, 85, 26, 86, 46], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [48, 57, 86, 27, 94, 29, 43], ⟨269, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 58, 87, 28, 93, 65, 64], ⟨456, true, (106731/1000000)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (106731/1000000)⟩, ⟨269, false, (158613/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨267, true, (123047/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [50, 59, 88, 29, 86, 8], ⟨689, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 56, 88, 26, 95, 1, 65], ⟨457, true, (106537/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 1, 23, 90, 104, 86, 22], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 33, 90, 25, 105, 87, 23], ⟨237, true, (169531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 79, 85, 1, 28, 20, 2], ⟨567, true, (133187/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [52, 72, 84, 1, 102, 37, 54], ⟨78, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [53, 73, 85, 2, 84, 18], ⟨789, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 62, 86, 10, 90, 7, 71], ⟨457, true, (106837/1000000)⟩⟩]
def state6 : List Endpoint := [⟨457, true, (106837/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (133187/1000000)⟩, ⟨237, true, (169531/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨457, true, (106537/1000000)⟩, ⟨689, true, (123529/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [53, 1, 87, 27, 107, 31, 97], ⟨17, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [53, 20, 44, 84, 24, 73, 70], ⟨569, true, (175211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [54, 73, 43, 27, 112, 111, 109], ⟨27, true, (13021/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [55, 74, 44, 28, 88, 54], ⟨357, false, (161597/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 75, 45, 29, 27, 76, 73], ⟨579, true, (117429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [56, 22, 48, 84, 87, 78, 23], ⟨468, true, (119557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 76, 47, 30, 88, 79, 24], ⟨478, true, (176417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [3, 10, 85, 86, 117, 115, 4], ⟨26, true, (53163/500000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (53163/500000)⟩, ⟨478, true, (176417/1000000)⟩, ⟨468, true, (119557/1000000)⟩, ⟨579, true, (117429/1000000)⟩, ⟨357, false, (161597/250000)⟩, ⟨27, true, (13021/125000)⟩, ⟨569, true, (175211/1000000)⟩, ⟨17, true, (117661/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨26, true, (53163/500000)⟩, ⟨478, true, (176417/1000000)⟩, ⟨468, true, (119557/1000000)⟩, ⟨579, true, (117429/1000000)⟩, ⟨569, true, (175211/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (133187/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨146, true, (78243/250000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨18, true, (32543/100000)⟩, ⟨467, true, (31743/250000)⟩, ⟨149, true, (2259/20000)⟩, ⟨358, true, (2259/20000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 13, 15, 16, 21, 22, 23, 27, 29, 30, 36, 39, 42, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 108, 110, 111, 112, 113, 115, 116, 117, 118] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [29, 4, 55, 58, 59, 17], ⟨136, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [30, 5, 56, 59, 32, 54, 23], ⟨146, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [29, 45, 58, 59, 16, 7, 22], ⟨16, true, (147/800)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 50, 24, 53, 86, 84, 3], ⟨27, true, (53487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [30, 49, 5, 54, 68, 34, 27], ⟨357, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [31, 50, 6, 55, 68, 23], ⟨137, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [31, 48, 50, 53, 21, 16, 25], ⟨237, true, (48023/250000)⟩⟩, ⟨.polynomial 43, [83, 12, 56], ⟨15, true, (303661/1000000)⟩⟩]
def state8 : List Endpoint := [⟨15, true, (303661/1000000)⟩, ⟨237, true, (48023/250000)⟩, ⟨137, true, (123529/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (147/800)⟩, ⟨146, false, (315391/500000)⟩, ⟨136, true, (123529/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [84, 81, 11], ⟨59, true, (303429/1000000)⟩⟩, ⟨.polynomial 45, [6, 83, 55], ⟨18, true, (1479/4000)⟩⟩, ⟨.polynomial 46, [20, 78, 72], ⟨234, true, (303661/1000000)⟩⟩, ⟨.polynomial 47, [4, 77, 65], ⟨239, true, (94523/250000)⟩⟩, ⟨.polynomial 48, [70, 69, 21], ⟨357, true, (319187/1000000)⟩⟩, ⟨.polynomial 49, [71, 68, 17], ⟨359, true, (361211/1000000)⟩⟩, ⟨.polynomial 50, [13, 70, 60], ⟨138, true, (309529/1000000)⟩⟩, ⟨.polynomial 51, [9, 69, 59], ⟨139, true, (309529/1000000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (319187/1000000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (1479/4000)⟩, ⟨59, true, (303429/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [72, 71, 27], ⟨389, true, (309529/1000000)⟩⟩, ⟨.polynomial 53, [67, 18, 62], ⟨148, true, (362417/1000000)⟩⟩, ⟨.polynomial 54, [67, 27, 65], ⟨156, true, (319187/1000000)⟩⟩, ⟨.polynomial 55, [64, 63, 26], ⟨189, true, (309529/1000000)⟩⟩, ⟨.polynomial 2, [84, 5, 81, 79, 51], ⟨358, true, (29313/250000)⟩⟩, ⟨.polynomial 3, [80, 76, 79, 5, 50], ⟨136, true, (123943/1000000)⟩⟩, ⟨.polynomial 56, [83, 73, 82, 74, 35], ⟨489, true, (151941/1000000)⟩⟩, ⟨.polynomial 57, [2, 74, 9, 75, 36], ⟨589, true, (29083/200000)⟩⟩]
def state10 : List Endpoint := [⟨589, true, (29083/200000)⟩, ⟨489, true, (151941/1000000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨189, true, (309529/1000000)⟩, ⟨156, true, (319187/1000000)⟩, ⟨148, true, (362417/1000000)⟩, ⟨389, true, (309529/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [87, 72, 8, 77, 54], ⟨149, true, (29313/250000)⟩⟩, ⟨.polynomial 6, [88, 70, 10, 75, 51], ⟨137, true, (123943/1000000)⟩⟩, ⟨.polynomial 7, [106, 9, 98, 97, 58], ⟨38, true, (27323/250000)⟩⟩, ⟨.polynomial 8, [101, 7, 99, 73, 64], ⟨689, true, (123943/1000000)⟩⟩, ⟨.polynomial 10, [107, 8, 103, 93, 64], ⟨129, true, (27323/250000)⟩⟩, ⟨.polynomial 12, [95, 12, 94, 83, 63], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 16, [107, 4, 36, 44, 106, 93, 60], ⟨47, true, (66101/500000)⟩⟩, ⟨.polynomial 17, [101, 9, 43, 46, 99, 90, 62], ⟨256, true, (16521/125000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (16521/125000)⟩, ⟨47, true, (66101/500000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨689, true, (123943/1000000)⟩, ⟨38, true, (27323/250000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [48, 86, 79, 92, 82, 87, 60], ⟨467, true, (13251/100000)⟩⟩, ⟨.polynomial 58, [111, 80, 25, 90, 47, 42, 63], ⟨67, true, (13149/100000)⟩⟩, ⟨.polynomial 22, [23, 81, 103, 91, 49, 1, 65], ⟨267, true, (5251/40000)⟩⟩, ⟨.polynomial 59, [118, 7, 103, 107, 35, 12, 67], ⟨46, true, (116737/1000000)⟩⟩, ⟨.polynomial 23, [118, 6, 112, 101, 32, 12, 72], ⟨257, true, (116053/1000000)⟩⟩, ⟨.polynomial 25, [3, 111, 80], ⟨78, true, (31749/100000)⟩⟩, ⟨.polynomial 26, [4, 111, 80], ⟨69, true, (31749/100000)⟩⟩, ⟨.polynomial 28, [4, 106, 82], ⟨278, true, (12691/40000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (12691/40000)⟩, ⟨69, true, (31749/100000)⟩, ⟨78, true, (31749/100000)⟩, ⟨257, true, (116053/1000000)⟩, ⟨46, true, (116737/1000000)⟩, ⟨267, true, (5251/40000)⟩, ⟨67, true, (13149/100000)⟩, ⟨467, true, (13251/100000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [5, 106, 82], ⟨269, true, (12691/40000)⟩⟩, ⟨.polynomial 30, [103, 98, 8], ⟨347, true, (31851/100000)⟩⟩, ⟨.polynomial 33, [20, 98, 88], ⟨138, true, (309943/1000000)⟩⟩, ⟨.polynomial 34, [17, 97, 87], ⟨139, true, (309943/1000000)⟩⟩, ⟨.polynomial 35, [100, 99, 16], ⟨389, true, (309943/1000000)⟩⟩, ⟨.polynomial 36, [95, 12, 92], ⟨146, true, (31851/100000)⟩⟩, ⟨.polynomial 39, [91, 90, 16], ⟨189, true, (309943/1000000)⟩⟩, ⟨.polynomial 60, [29, 71], ⟨489, true, (38343/250000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (38343/250000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨146, true, (31851/100000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨347, true, (31851/100000)⟩, ⟨269, true, (12691/40000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨489, true, (38343/250000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨146, true, (31851/100000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨347, true, (31851/100000)⟩, ⟨269, true, (12691/40000)⟩, ⟨278, true, (12691/40000)⟩, ⟨69, true, (31749/100000)⟩, ⟨78, true, (31749/100000)⟩, ⟨257, true, (116053/1000000)⟩, ⟨46, true, (116737/1000000)⟩, ⟨67, true, (13149/100000)⟩, ⟨256, true, (16521/125000)⟩, ⟨47, true, (66101/500000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨38, true, (27323/250000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨156, true, (319187/1000000)⟩, ⟨148, true, (362417/1000000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (319187/1000000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (1479/4000)⟩, ⟨59, true, (303429/1000000)⟩, ⟨15, true, (303661/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (147/800)⟩, ⟨26, true, (53163/500000)⟩, ⟨468, true, (119557/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23, 26, 27, 29, 30, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 48, 50, 53, 54, 56, 60, 61, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 40, [28], ⟨123, true, (303661/1000000)⟩⟩, ⟨.polynomial 41, [32], ⟨13, true, (303661/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [59, 69, 39, 17, 32, 70, 67], ⟨579, true, (118989/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 69, 40, 94, 15, 43, 5], ⟨467, true, (137983/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [59, 1, 92, 95, 39, 18, 11], ⟨267, true, (34923/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [59, 68, 94, 39, 98, 22, 54], ⟨269, false, (317009/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [60, 69, 95, 40, 93, 7], ⟨689, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [46, 67, 96, 20, 99, 45, 76], ⟨456, true, (106853/1000000)⟩⟩]
def state14 : List Endpoint := [⟨456, true, (106853/1000000)⟩, ⟨689, true, (61997/500000)⟩, ⟨269, false, (317009/500000)⟩, ⟨267, true, (34923/250000)⟩, ⟨467, true, (137983/1000000)⟩, ⟨579, true, (118989/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 1, 17, 97, 106, 94, 35], ⟨236, true, (123249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [62, 25, 97, 19, 107, 95, 36], ⟨237, true, (49067/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 88, 94, 1, 21, 36, 48], ⟨567, true, (69029/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [62, 82, 93, 1, 105, 29, 64], ⟨78, false, (317009/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [63, 83, 94, 2, 93, 15], ⟨789, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [63, 49, 96, 97, 46, 28, 23], ⟨67, true, (140193/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 73, 96, 9, 99, 6, 82], ⟨457, true, (6679/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [64, 2, 97, 23, 110, 44, 105], ⟨17, true, (30591/250000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (30591/250000)⟩, ⟨457, true, (6679/62500)⟩, ⟨67, true, (140193/1000000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨567, true, (69029/500000)⟩, ⟨237, true, (49067/250000)⟩, ⟨236, true, (123249/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [64, 18, 37, 94, 41, 84, 81], ⟨569, true, (38093/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 84, 36, 23, 42, 85, 82], ⟨579, true, (60729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [65, 41, 39, 93, 95, 87, 42], ⟨468, true, (60793/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 85, 38, 45, 96, 88, 43], ⟨478, true, (191111/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [52, 9, 94, 95, 118, 116, 53], ⟨26, true, (107069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [67, 4, 93, 96, 97, 25], ⟨136, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [68, 5, 94, 97, 70, 92, 42], ⟨146, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [68, 83, 96, 97, 21, 7, 52], ⟨16, true, (199119/1000000)⟩⟩]
def state16 : List Endpoint := [⟨16, true, (199119/1000000)⟩, ⟨146, false, (630251/1000000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨478, true, (191111/1000000)⟩, ⟨468, true, (60793/500000)⟩, ⟨579, true, (60729/500000)⟩, ⟨569, true, (38093/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨16, true, (199119/1000000)⟩, ⟨146, false, (630251/1000000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨478, true, (191111/1000000)⟩, ⟨468, true, (60793/500000)⟩, ⟨579, true, (60729/500000)⟩, ⟨569, true, (38093/200000)⟩, ⟨17, true, (30591/250000)⟩, ⟨457, true, (6679/62500)⟩, ⟨67, true, (140193/1000000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨567, true, (69029/500000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (106853/1000000)⟩, ⟨689, true, (61997/500000)⟩, ⟨267, true, (34923/250000)⟩, ⟨467, true, (137983/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨489, true, (38343/250000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨239, true, (94523/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 29, 46, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 47, 18, 50, 79, 77, 3], ⟨27, true, (21419/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [29, 46, 5, 51, 64, 32, 24], ⟨357, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [30, 47, 6, 52, 64, 24], ⟨137, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [30, 45, 47, 50, 23, 17, 27], ⟨237, true, (105509/500000)⟩⟩, ⟨.polynomial 43, [78, 12, 53], ⟨15, true, (77091/250000)⟩⟩, ⟨.polynomial 45, [5, 77, 51], ⟨18, true, (385119/1000000)⟩⟩, ⟨.polynomial 61, [16, 77, 48], ⟨69, true, (326193/1000000)⟩⟩, ⟨.polynomial 62, [17, 79, 50], ⟨78, true, (326193/1000000)⟩⟩]
def state17 : List Endpoint := [⟨78, true, (326193/1000000)⟩, ⟨69, true, (326193/1000000)⟩, ⟨18, true, (385119/1000000)⟩, ⟨15, true, (77091/250000)⟩, ⟨237, true, (105509/500000)⟩, ⟨137, true, (61997/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 46, [22, 75, 69], ⟨234, true, (309249/1000000)⟩⟩, ⟨.polynomial 47, [5, 74, 63], ⟨239, true, (198509/500000)⟩⟩, ⟨.polynomial 63, [27, 75, 52], ⟨269, true, (81423/250000)⟩⟩, ⟨.polynomial 64, [28, 77, 54], ⟨278, true, (81423/250000)⟩⟩, ⟨.polynomial 65, [73, 69, 30], ⟨347, true, (323983/1000000)⟩⟩, ⟨.polynomial 48, [71, 70, 26], ⟨357, true, (162029/500000)⟩⟩, ⟨.polynomial 49, [72, 69, 21], ⟨359, true, (75293/200000)⟩⟩, ⟨.polynomial 50, [17, 71, 61], ⟨138, true, (154997/500000)⟩⟩]
def state18 : List Endpoint := [⟨138, true, (154997/500000)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (162029/500000)⟩, ⟨347, true, (323983/1000000)⟩, ⟨278, true, (81423/250000)⟩, ⟨269, true, (81423/250000)⟩, ⟨239, true, (198509/500000)⟩, ⟨234, true, (309249/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [13, 70, 60], ⟨139, true, (154997/500000)⟩⟩, ⟨.polynomial 52, [73, 72, 33], ⟨389, true, (154997/500000)⟩⟩, ⟨.polynomial 66, [68, 36, 65], ⟨146, true, (323983/1000000)⟩⟩, ⟨.polynomial 53, [69, 23, 64], ⟨148, true, (377111/1000000)⟩⟩, ⟨.polynomial 54, [69, 33, 67], ⟨156, true, (162029/500000)⟩⟩, ⟨.polynomial 55, [66, 65, 32], ⟨189, true, (154997/500000)⟩⟩, ⟨.polynomial 2, [85, 6, 82, 81, 54], ⟨358, true, (117317/1000000)⟩⟩, ⟨.polynomial 3, [82, 78, 81, 6, 53], ⟨136, true, (124001/1000000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨189, true, (154997/500000)⟩, ⟨156, true, (162029/500000)⟩, ⟨148, true, (377111/1000000)⟩, ⟨146, true, (323983/1000000)⟩, ⟨389, true, (154997/500000)⟩, ⟨139, true, (154997/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [1, 75, 9, 76, 49], ⟨589, true, (150071/1000000)⟩⟩, ⟨.polynomial 5, [87, 73, 8, 78, 56], ⟨149, true, (117317/1000000)⟩⟩, ⟨.polynomial 6, [88, 71, 10, 76, 54], ⟨137, true, (124001/1000000)⟩⟩, ⟨.polynomial 8, [99, 5, 97, 73, 65], ⟨689, true, (124001/1000000)⟩⟩, ⟨.polynomial 10, [104, 6, 101, 92, 65], ⟨129, true, (21869/200000)⟩⟩, ⟨.polynomial 12, [94, 11, 93, 83, 64], ⟨789, true, (124001/1000000)⟩⟩, ⟨.polynomial 16, [105, 3, 39, 49, 104, 92, 61], ⟨47, true, (135229/1000000)⟩⟩, ⟨.polynomial 17, [99, 7, 46, 51, 98, 90, 63], ⟨256, true, (5409/40000)⟩⟩]
def state20 : List Endpoint := [⟨256, true, (5409/40000)⟩, ⟨47, true, (135229/1000000)⟩, ⟨789, true, (124001/1000000)⟩, ⟨129, true, (21869/200000)⟩, ⟨689, true, (124001/1000000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨589, true, (150071/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 59, [111, 4, 99, 102, 35, 53, 65], ⟨46, true, (29263/250000)⟩⟩, ⟨.polynomial 23, [111, 3, 107, 97, 32, 8, 70], ⟨257, true, (58327/500000)⟩⟩, ⟨.polynomial 33, [10, 90, 80], ⟨138, true, (310001/1000000)⟩⟩, ⟨.polynomial 34, [8, 89, 79], ⟨139, true, (310001/1000000)⟩⟩, ⟨.polynomial 35, [92, 91, 8], ⟨389, true, (310001/1000000)⟩⟩, ⟨.polynomial 39, [82, 81, 7], ⟨189, true, (310001/1000000)⟩⟩, ⟨.polynomial 60, [18, 64], ⟨489, true, (159591/1000000)⟩⟩, ⟨.polynomial 40, [30], ⟨123, true, (309249/1000000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (309249/1000000)⟩, ⟨489, true, (159591/1000000)⟩, ⟨189, true, (310001/1000000)⟩, ⟨389, true, (310001/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨257, true, (58327/500000)⟩, ⟨46, true, (29263/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 41, [35], ⟨13, true, (77091/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [81, 90, 49, 115, 8, 56, 22], ⟨467, true, (69443/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [81, 48, 113, 116, 45, 10, 31], ⟨267, true, (70921/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [81, 89, 115, 43, 119, 14, 76], ⟨269, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [82, 90, 116, 44, 114, 6], ⟨689, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [57, 88, 117, 55, 120, 54, 97], ⟨456, true, (53433/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [83, 1, 39, 118, 126, 115, 36], ⟨236, true, (125257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [83, 108, 114, 0, 13, 33, 56], ⟨567, true, (4339/31250)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (4339/31250)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (70921/500000)⟩, ⟨467, true, (69443/500000)⟩, ⟨13, true, (77091/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨567, true, (4339/31250)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (70921/500000)⟩, ⟨467, true, (69443/500000)⟩, ⟨13, true, (77091/250000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (159591/1000000)⟩, ⟨389, true, (310001/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨47, true, (135229/1000000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨156, true, (162029/500000)⟩, ⟨148, true, (377111/1000000)⟩, ⟨146, true, (323983/1000000)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (162029/500000)⟩, ⟨347, true, (323983/1000000)⟩, ⟨278, true, (81423/250000)⟩, ⟨239, true, (198509/500000)⟩, ⟨78, true, (326193/1000000)⟩, ⟨18, true, (385119/1000000)⟩, ⟨237, true, (105509/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨468, true, (60793/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 17, 21, 22, 24, 25, 27, 28, 29, 33, 34, 35, 36, 38, 40, 42, 44, 46, 47, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [41, 59, 70, 28, 69, 10], ⟨789, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [41, 32, 72, 73, 31, 14, 27], ⟨67, true, (35483/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 49, 72, 7, 75, 4, 58], ⟨457, true, (53433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [42, 2, 73, 27, 84, 30, 81], ⟨17, true, (24799/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [42, 24, 20, 70, 25, 60, 57], ⟨569, true, (98889/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 60, 19, 28, 26, 61, 58], ⟨579, true, (30769/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [43, 24, 22, 69, 71, 63, 25], ⟨468, true, (24629/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 61, 21, 29, 72, 64, 26], ⟨478, true, (198041/1000000)⟩⟩]
def state23 : List Endpoint := [⟨478, true, (198041/1000000)⟩, ⟨468, true, (24629/200000)⟩, ⟨579, true, (30769/250000)⟩, ⟨569, true, (98889/500000)⟩, ⟨17, true, (24799/200000)⟩, ⟨457, true, (53433/500000)⟩, ⟨67, true, (35483/250000)⟩, ⟨789, true, (62001/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [37, 8, 70, 71, 92, 90, 38], ⟨26, true, (107099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [45, 4, 69, 72, 73, 20], ⟨136, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [46, 5, 70, 73, 48, 68, 25], ⟨146, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [46, 59, 72, 73, 18, 7, 38], ⟨16, true, (2547/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 64, 18, 67, 95, 93, 3], ⟨27, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [47, 63, 5, 68, 81, 50, 30], ⟨357, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [48, 64, 6, 69, 81, 26], ⟨137, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [48, 62, 64, 67, 23, 16, 40], ⟨237, true, (5429/25000)⟩⟩]
def state24 : List Endpoint := [⟨237, true, (5429/25000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨16, true, (2547/12500)⟩, ⟨146, false, (630243/1000000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 43, [95, 12, 70], ⟨15, true, (61999/200000)⟩⟩, ⟨.polynomial 45, [5, 94, 68], ⟨18, true, (1218/3125)⟩⟩, ⟨.polynomial 61, [16, 94, 65], ⟨69, true, (81983/250000)⟩⟩, ⟨.polynomial 62, [17, 96, 67], ⟨78, true, (81983/250000)⟩⟩, ⟨.polynomial 46, [21, 92, 86], ⟨234, true, (311257/1000000)⟩⟩, ⟨.polynomial 47, [5, 91, 80], ⟨239, true, (10079/25000)⟩⟩, ⟨.polynomial 63, [27, 92, 69], ⟨269, true, (163921/500000)⟩⟩, ⟨.polynomial 64, [28, 94, 71], ⟨278, true, (163921/500000)⟩⟩]
def state25 : List Endpoint := [⟨278, true, (163921/500000)⟩, ⟨269, true, (163921/500000)⟩, ⟨239, true, (10079/25000)⟩, ⟨234, true, (311257/1000000)⟩, ⟨78, true, (81983/250000)⟩, ⟨69, true, (81983/250000)⟩, ⟨18, true, (1218/3125)⟩, ⟨15, true, (61999/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨278, true, (163921/500000)⟩, ⟨269, true, (163921/500000)⟩, ⟨239, true, (10079/25000)⟩, ⟨234, true, (311257/1000000)⟩, ⟨78, true, (81983/250000)⟩, ⟨69, true, (81983/250000)⟩, ⟨18, true, (1218/3125)⟩, ⟨15, true, (61999/200000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩, ⟨478, true, (198041/1000000)⟩, ⟨468, true, (24629/200000)⟩, ⟨579, true, (30769/250000)⟩, ⟨569, true, (98889/500000)⟩, ⟨17, true, (24799/200000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨567, true, (4339/31250)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨467, true, (69443/500000)⟩, ⟨13, true, (77091/250000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (159591/1000000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 30, 31, 32, 33, 56, 57, 59, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [57, 53, 23], ⟨347, true, (162443/500000)⟩⟩, ⟨.polynomial 48, [55, 54, 21], ⟨357, true, (20303/62500)⟩⟩, ⟨.polynomial 49, [56, 53, 18], ⟨359, true, (191889/500000)⟩⟩, ⟨.polynomial 66, [50, 26, 47], ⟨146, true, (162443/500000)⟩⟩, ⟨.polynomial 53, [51, 17, 46], ⟨148, true, (384041/1000000)⟩⟩, ⟨.polynomial 54, [51, 25, 49], ⟨156, true, (20303/62500)⟩⟩, ⟨.polynomial 16, [75, 14, 24, 30, 74, 64, 36], ⟨47, true, (135803/1000000)⟩⟩, ⟨.polynomial 17, [69, 18, 28, 32, 68, 62, 38], ⟨256, true, (135911/1000000)⟩⟩]
def state26 : List Endpoint := [⟨256, true, (135911/1000000)⟩, ⟨47, true, (135803/1000000)⟩, ⟨156, true, (20303/62500)⟩, ⟨148, true, (384041/1000000)⟩, ⟨146, true, (162443/500000)⟩, ⟨359, true, (191889/500000)⟩, ⟨357, true, (20303/62500)⟩, ⟨347, true, (162443/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [79, 58, 76, 10, 18, 5, 46], ⟨257, true, (29411/250000)⟩⟩, ⟨.polynomial 59, [81, 31, 70, 73, 21, 35, 41], ⟨46, true, (58909/500000)⟩⟩, ⟨.polynomial 60, [5, 37], ⟨489, true, (162523/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨123, true, (311257/1000000)⟩⟩, ⟨.polynomial 41, [19], ⟨13, true, (61999/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 59, 30, 81, 3, 34, 9], ⟨467, true, (13913/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 29, 79, 82, 26, 6, 15], ⟨267, true, (17783/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 37, 20, 81, 88, 78, 17], ⟨236, true, (125909/1000000)⟩⟩]
def state27 : List Endpoint := [⟨236, true, (125909/1000000)⟩, ⟨267, true, (17783/125000)⟩, ⟨467, true, (13913/100000)⟩, ⟨13, true, (61999/200000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨489, true, (162523/1000000)⟩, ⟨46, true, (58909/500000)⟩, ⟨257, true, (29411/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 73, 77, 0, 7, 14, 34], ⟨567, true, (1391/10000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 31, 77, 78, 27, 10, 21], ⟨67, true, (71131/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [50, 37, 77, 18, 88, 24, 85], ⟨17, true, (124487/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [50, 15, 30, 76, 16, 67, 64], ⟨569, true, (200781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 67, 28, 19, 17, 68, 65], ⟨579, true, (30963/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [51, 15, 32, 75, 77, 70, 16], ⟨468, true, (3097/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 68, 30, 20, 78, 71, 17], ⟨478, true, (100433/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [32, 6, 76, 77, 96, 94, 33], ⟨26, true, (1071/10000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (1071/10000)⟩, ⟨478, true, (100433/500000)⟩, ⟨468, true, (3097/25000)⟩, ⟨579, true, (30963/250000)⟩, ⟨569, true, (200781/1000000)⟩, ⟨17, true, (124487/1000000)⟩, ⟨67, true, (71131/500000)⟩, ⟨567, true, (1391/10000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [53, 64, 76, 77, 11, 5, 30], ⟨16, true, (205199/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [53, 64, 66, 69, 13, 9, 27], ⟨237, true, (27399/125000)⟩⟩, ⟨.polynomial 43, [94, 7, 72], ⟨15, true, (310487/1000000)⟩⟩, ⟨.polynomial 45, [2, 93, 70], ⟨18, true, (391199/1000000)⟩⟩, ⟨.polynomial 61, [10, 93, 67], ⟨69, true, (164131/500000)⟩⟩, ⟨.polynomial 62, [11, 95, 69], ⟨78, true, (164131/500000)⟩⟩, ⟨.polynomial 46, [14, 91, 87], ⟨234, true, (311909/1000000)⟩⟩, ⟨.polynomial 47, [5, 90, 81], ⟨239, true, (50649/125000)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (50649/125000)⟩, ⟨234, true, (311909/1000000)⟩, ⟨78, true, (164131/500000)⟩, ⟨69, true, (164131/500000)⟩, ⟨18, true, (391199/1000000)⟩, ⟨15, true, (310487/1000000)⟩, ⟨237, true, (27399/125000)⟩, ⟨16, true, (205199/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨239, true, (50649/125000)⟩, ⟨234, true, (311909/1000000)⟩, ⟨78, true, (164131/500000)⟩, ⟨69, true, (164131/500000)⟩, ⟨18, true, (391199/1000000)⟩, ⟨15, true, (310487/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨478, true, (100433/500000)⟩, ⟨468, true, (3097/25000)⟩, ⟨579, true, (30963/250000)⟩, ⟨569, true, (200781/1000000)⟩, ⟨17, true, (124487/1000000)⟩, ⟨567, true, (1391/10000)⟩, ⟨267, true, (17783/125000)⟩, ⟨467, true, (13913/100000)⟩, ⟨13, true, (61999/200000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨489, true, (162523/1000000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 40, 42, 43, 50, 51, 53, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 63, [13, 57, 37], ⟨269, true, (41033/125000)⟩⟩, ⟨.polynomial 64, [14, 59, 39], ⟨278, true, (41033/125000)⟩⟩, ⟨.polynomial 65, [57, 53, 16], ⟨347, true, (32513/100000)⟩⟩, ⟨.polynomial 48, [55, 54, 15], ⟨357, true, (3251/10000)⟩⟩, ⟨.polynomial 49, [56, 53, 14], ⟨359, true, (386781/1000000)⟩⟩, ⟨.polynomial 66, [50, 19, 47], ⟨146, true, (32513/100000)⟩⟩, ⟨.polynomial 53, [51, 13, 46], ⟨148, true, (193433/500000)⟩⟩, ⟨.polynomial 54, [51, 19, 49], ⟨156, true, (3251/10000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (3251/10000)⟩, ⟨148, true, (193433/500000)⟩, ⟨146, true, (32513/100000)⟩, ⟨359, true, (386781/1000000)⟩, ⟨357, true, (3251/10000)⟩, ⟨347, true, (32513/100000)⟩, ⟨278, true, (41033/125000)⟩, ⟨269, true, (41033/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [75, 26, 29, 23, 74, 64, 36], ⟨47, true, (68001/500000)⟩⟩, ⟨.polynomial 17, [69, 29, 32, 25, 68, 62, 38], ⟨256, true, (34039/250000)⟩⟩, ⟨.polynomial 67, [79, 58, 76, 10, 29, 5, 46], ⟨257, true, (118277/1000000)⟩⟩, ⟨.polynomial 59, [81, 35, 70, 73, 17, 28, 41], ⟨46, true, (3693/31250)⟩⟩, ⟨.polynomial 60, [5, 37], ⟨489, true, (163719/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨123, true, (311909/1000000)⟩⟩, ⟨.polynomial 41, [19], ⟨13, true, (310487/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 59, 26, 81, 3, 38, 9], ⟨467, true, (27843/200000)⟩⟩]
def state31 : List Endpoint := [⟨467, true, (27843/200000)⟩, ⟨13, true, (310487/1000000)⟩, ⟨123, true, (311909/1000000)⟩, ⟨489, true, (163719/1000000)⟩, ⟨46, true, (3693/31250)⟩, ⟨257, true, (118277/1000000)⟩, ⟨256, true, (34039/250000)⟩, ⟨47, true, (68001/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 25, 79, 82, 22, 6, 15], ⟨267, true, (71179/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 41, 20, 81, 88, 78, 17], ⟨236, true, (31531/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 73, 77, 0, 7, 14, 39], ⟨567, true, (5569/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 27, 77, 78, 38, 10, 21], ⟨67, true, (2224/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [50, 42, 77, 18, 88, 24, 85], ⟨17, true, (779/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [50, 15, 41, 76, 16, 67, 64], ⟨569, true, (25247/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 67, 40, 19, 17, 68, 65], ⟨579, true, (124171/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [51, 15, 43, 75, 77, 70, 16], ⟨468, true, (6209/50000)⟩⟩]
def state32 : List Endpoint := [⟨468, true, (6209/50000)⟩, ⟨579, true, (124171/1000000)⟩, ⟨569, true, (25247/125000)⟩, ⟨17, true, (779/6250)⟩, ⟨67, true, (2224/15625)⟩, ⟨567, true, (5569/40000)⟩, ⟨236, true, (31531/250000)⟩, ⟨267, true, (71179/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 68, 42, 20, 78, 71, 17], ⟨478, true, (201997/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [52, 63, 75, 76, 10, 4, 29], ⟨16, true, (205643/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [52, 63, 65, 68, 12, 8, 26], ⟨237, true, (109931/500000)⟩⟩, ⟨.polynomial 43, [93, 6, 71], ⟨15, true, (3883/12500)⟩⟩, ⟨.polynomial 45, [2, 92, 69], ⟨18, true, (391643/1000000)⟩⟩, ⟨.polynomial 61, [9, 92, 66], ⟨69, true, (20521/62500)⟩⟩, ⟨.polynomial 62, [10, 94, 68], ⟨78, true, (20521/62500)⟩⟩, ⟨.polynomial 46, [13, 90, 86], ⟨234, true, (78031/250000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (78031/250000)⟩, ⟨78, true, (20521/62500)⟩, ⟨69, true, (20521/62500)⟩, ⟨18, true, (391643/1000000)⟩, ⟨15, true, (3883/12500)⟩, ⟨237, true, (109931/500000)⟩, ⟨16, true, (205643/1000000)⟩, ⟨478, true, (201997/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨234, true, (78031/250000)⟩, ⟨78, true, (20521/62500)⟩, ⟨69, true, (20521/62500)⟩, ⟨18, true, (391643/1000000)⟩, ⟨15, true, (3883/12500)⟩, ⟨237, true, (109931/500000)⟩, ⟨478, true, (201997/1000000)⟩, ⟨468, true, (6209/50000)⟩, ⟨579, true, (124171/1000000)⟩, ⟨569, true, (25247/125000)⟩, ⟨17, true, (779/6250)⟩, ⟨567, true, (5569/40000)⟩, ⟨267, true, (71179/500000)⟩, ⟨467, true, (27843/200000)⟩, ⟨13, true, (310487/1000000)⟩, ⟨123, true, (311909/1000000)⟩, ⟨489, true, (163719/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 38, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [5, 57, 48], ⟨239, true, (202931/500000)⟩⟩, ⟨.polynomial 63, [13, 58, 38], ⟨269, true, (164179/500000)⟩⟩, ⟨.polynomial 64, [14, 60, 40], ⟨278, true, (164179/500000)⟩⟩, ⟨.polynomial 65, [58, 54, 16], ⟨347, true, (65043/200000)⟩⟩, ⟨.polynomial 48, [56, 55, 15], ⟨357, true, (13009/40000)⟩⟩, ⟨.polynomial 49, [57, 54, 14], ⟨359, true, (48497/125000)⟩⟩, ⟨.polynomial 66, [51, 19, 48], ⟨146, true, (65043/200000)⟩⟩, ⟨.polynomial 53, [52, 13, 47], ⟨148, true, (387997/1000000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (387997/1000000)⟩, ⟨146, true, (65043/200000)⟩, ⟨359, true, (48497/125000)⟩, ⟨357, true, (13009/40000)⟩, ⟨347, true, (65043/200000)⟩, ⟨278, true, (164179/500000)⟩, ⟨269, true, (164179/500000)⟩, ⟨239, true, (202931/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 54, [52, 19, 50], ⟨156, true, (13009/40000)⟩⟩, ⟨.polynomial 16, [76, 27, 30, 23, 75, 65, 37], ⟨47, true, (68031/500000)⟩⟩, ⟨.polynomial 17, [70, 30, 33, 25, 69, 63, 39], ⟨256, true, (27247/200000)⟩⟩, ⟨.polynomial 67, [80, 59, 77, 10, 30, 5, 47], ⟨257, true, (118513/1000000)⟩⟩, ⟨.polynomial 59, [82, 36, 71, 74, 29, 28, 42], ⟨46, true, (59161/500000)⟩⟩, ⟨.polynomial 60, [5, 38], ⟨489, true, (164197/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨123, true, (78031/250000)⟩⟩, ⟨.polynomial 41, [19], ⟨13, true, (3883/12500)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (3883/12500)⟩, ⟨123, true, (78031/250000)⟩, ⟨489, true, (164197/1000000)⟩, ⟨46, true, (59161/500000)⟩, ⟨257, true, (118513/1000000)⟩, ⟨256, true, (27247/200000)⟩, ⟨47, true, (68031/500000)⟩, ⟨156, true, (13009/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 60, 26, 82, 3, 39, 9], ⟨467, true, (8703/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [51, 25, 80, 83, 34, 6, 15], ⟨267, true, (142383/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 42, 20, 82, 89, 79, 17], ⟨236, true, (31549/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 74, 78, 0, 7, 14, 40], ⟨567, true, (34819/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 27, 78, 79, 39, 10, 21], ⟨67, true, (28471/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [51, 43, 78, 18, 89, 24, 86], ⟨17, true, (124687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [51, 15, 42, 77, 16, 68, 65], ⟨569, true, (12653/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 68, 41, 19, 17, 69, 66], ⟨579, true, (62149/500000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (62149/500000)⟩, ⟨569, true, (12653/62500)⟩, ⟨17, true, (124687/1000000)⟩, ⟨67, true, (28471/200000)⟩, ⟨567, true, (34819/250000)⟩, ⟨236, true, (31549/250000)⟩, ⟨267, true, (142383/1000000)⟩, ⟨467, true, (8703/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [52, 15, 44, 76, 78, 71, 16], ⟨468, true, (1243/10000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 69, 43, 20, 79, 72, 17], ⟨478, true, (202459/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [53, 64, 76, 77, 10, 4, 29], ⟨16, true, (10289/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [53, 64, 66, 69, 12, 8, 26], ⟨237, true, (220083/1000000)⟩⟩, ⟨.polynomial 43, [94, 6, 72], ⟨15, true, (310687/1000000)⟩⟩, ⟨.polynomial 45, [2, 93, 70], ⟨18, true, (19589/50000)⟩⟩, ⟨.polynomial 61, [9, 93, 67], ⟨69, true, (65671/200000)⟩⟩, ⟨.polynomial 62, [10, 95, 69], ⟨78, true, (65671/200000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (65671/200000)⟩, ⟨69, true, (65671/200000)⟩, ⟨18, true, (19589/50000)⟩, ⟨15, true, (310687/1000000)⟩, ⟨237, true, (220083/1000000)⟩, ⟨16, true, (10289/50000)⟩, ⟨478, true, (202459/1000000)⟩, ⟨468, true, (1243/10000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨78, true, (65671/200000)⟩, ⟨69, true, (65671/200000)⟩, ⟨18, true, (19589/50000)⟩, ⟨15, true, (310687/1000000)⟩, ⟨237, true, (220083/1000000)⟩, ⟨478, true, (202459/1000000)⟩, ⟨468, true, (1243/10000)⟩, ⟨579, true, (62149/500000)⟩, ⟨569, true, (12653/62500)⟩, ⟨17, true, (124687/1000000)⟩, ⟨567, true, (34819/250000)⟩, ⟨236, true, (31549/250000)⟩, ⟨267, true, (142383/1000000)⟩, ⟨467, true, (8703/62500)⟩, ⟨13, true, (3883/12500)⟩, ⟨123, true, (78031/250000)⟩, ⟨489, true, (164197/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (103881183003/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 46, [11, 59, 55], ⟨234, true, (78049/250000)⟩⟩, ⟨.polynomial 47, [5, 58, 49], ⟨239, true, (406083/1000000)⟩⟩, ⟨.polynomial 63, [14, 59, 39], ⟨269, true, (328383/1000000)⟩⟩, ⟨.polynomial 64, [15, 61, 41], ⟨278, true, (328383/1000000)⟩⟩, ⟨.polynomial 65, [59, 55, 17], ⟨347, true, (5082/15625)⟩⟩, ⟨.polynomial 48, [57, 56, 15], ⟨357, true, (81319/250000)⟩⟩, ⟨.polynomial 49, [58, 55, 14], ⟨359, true, (12139/31250)⟩⟩, ⟨.polynomial 66, [52, 20, 49], ⟨146, true, (5082/15625)⟩⟩]
def state38 : List Endpoint := [⟨146, true, (5082/15625)⟩, ⟨359, true, (12139/31250)⟩, ⟨357, true, (81319/250000)⟩, ⟨347, true, (5082/15625)⟩, ⟨278, true, (328383/1000000)⟩, ⟨269, true, (328383/1000000)⟩, ⟨239, true, (406083/1000000)⟩, ⟨234, true, (78049/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 53, [53, 13, 48], ⟨148, true, (388459/1000000)⟩⟩, ⟨.polynomial 54, [53, 19, 51], ⟨156, true, (81319/250000)⟩⟩, ⟨.polynomial 16, [77, 28, 31, 24, 76, 66, 38], ⟨47, true, (136081/1000000)⟩⟩, ⟨.polynomial 17, [71, 31, 34, 26, 70, 64, 40], ⟨256, true, (68131/500000)⟩⟩, ⟨.polynomial 67, [81, 60, 78, 10, 31, 5, 48], ⟨257, true, (59301/500000)⟩⟩, ⟨.polynomial 59, [83, 37, 72, 75, 30, 29, 43], ⟨46, true, (118381/1000000)⟩⟩, ⟨.polynomial 60, [5, 39], ⟨489, true, (164393/1000000)⟩⟩, ⟨.polynomial 40, [14], ⟨123, true, (78049/250000)⟩⟩]
def state39 : List Endpoint := [⟨123, true, (78049/250000)⟩, ⟨489, true, (164393/1000000)⟩, ⟨46, true, (118381/1000000)⟩, ⟨257, true, (59301/500000)⟩, ⟨256, true, (68131/500000)⟩, ⟨47, true, (136081/1000000)⟩, ⟨156, true, (81319/250000)⟩, ⟨148, true, (388459/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [19], ⟨13, true, (310687/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 61, 26, 83, 3, 40, 9], ⟨467, true, (139261/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 25, 81, 84, 35, 6, 15], ⟨267, true, (14239/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 43, 20, 83, 90, 80, 17], ⟨236, true, (126219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 75, 79, 0, 7, 14, 41], ⟨567, true, (4353/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 27, 79, 80, 40, 10, 21], ⟨67, true, (142361/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [52, 44, 79, 18, 90, 24, 87], ⟨17, true, (124701/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [52, 15, 43, 78, 16, 69, 66], ⟨569, true, (101317/500000)⟩⟩]
def state40 : List Endpoint := [⟨569, true, (101317/500000)⟩, ⟨17, true, (124701/1000000)⟩, ⟨67, true, (142361/1000000)⟩, ⟨567, true, (4353/31250)⟩, ⟨236, true, (126219/1000000)⟩, ⟨267, true, (14239/100000)⟩, ⟨467, true, (139261/1000000)⟩, ⟨13, true, (310687/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 69, 42, 19, 17, 70, 67], ⟨579, true, (31087/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [53, 15, 45, 77, 79, 72, 16], ⟨468, true, (124349/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 70, 44, 20, 80, 73, 17], ⟨478, true, (202647/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [54, 65, 77, 78, 10, 4, 29], ⟨16, true, (102911/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [54, 65, 67, 70, 12, 8, 26], ⟨237, true, (55039/250000)⟩⟩, ⟨.polynomial 45, [1, 93, 70], ⟨18, true, (195911/500000)⟩⟩, ⟨.polynomial 61, [8, 93, 67], ⟨69, true, (328361/1000000)⟩⟩, ⟨.polynomial 62, [9, 95, 69], ⟨78, true, (328361/1000000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (328361/1000000)⟩, ⟨69, true, (328361/1000000)⟩, ⟨18, true, (195911/500000)⟩, ⟨237, true, (55039/250000)⟩, ⟨16, true, (102911/500000)⟩, ⟨478, true, (202647/1000000)⟩, ⟨468, true, (124349/1000000)⟩, ⟨579, true, (31087/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (328361/1000000)⟩, ⟨69, true, (328361/1000000)⟩, ⟨18, true, (195911/500000)⟩, ⟨237, true, (55039/250000)⟩, ⟨478, true, (202647/1000000)⟩, ⟨468, true, (124349/1000000)⟩, ⟨579, true, (31087/250000)⟩, ⟨569, true, (101317/500000)⟩, ⟨17, true, (124701/1000000)⟩, ⟨567, true, (4353/31250)⟩, ⟨236, true, (126219/1000000)⟩, ⟨267, true, (14239/100000)⟩, ⟨467, true, (139261/1000000)⟩, ⟨13, true, (310687/1000000)⟩, ⟨123, true, (78049/250000)⟩, ⟨489, true, (164393/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 46, [10, 55, 51], ⟨234, true, (312219/1000000)⟩⟩, ⟨.polynomial 47, [4, 54, 46], ⟨239, true, (101539/250000)⟩⟩, ⟨.polynomial 63, [13, 55, 37], ⟨269, true, (32839/100000)⟩⟩, ⟨.polynomial 64, [14, 57, 39], ⟨278, true, (32839/100000)⟩⟩, ⟨.polynomial 65, [55, 51, 16], ⟨347, true, (325261/1000000)⟩⟩, ⟨.polynomial 48, [53, 52, 14], ⟨357, true, (20331/62500)⟩⟩, ⟨.polynomial 49, [54, 52, 13], ⟨359, true, (194317/500000)⟩⟩, ⟨.polynomial 66, [49, 19, 46], ⟨146, true, (325261/1000000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (325261/1000000)⟩, ⟨359, true, (194317/500000)⟩, ⟨357, true, (20331/62500)⟩, ⟨347, true, (325261/1000000)⟩, ⟨278, true, (32839/100000)⟩, ⟨269, true, (32839/100000)⟩, ⟨239, true, (101539/250000)⟩, ⟨234, true, (312219/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 53, [50, 12, 46], ⟨148, true, (388647/1000000)⟩⟩, ⟨.polynomial 16, [72, 26, 29, 22, 71, 61, 35], ⟨47, true, (68043/500000)⟩⟩, ⟨.polynomial 17, [66, 29, 32, 24, 65, 59, 37], ⟨256, true, (13627/100000)⟩⟩, ⟨.polynomial 67, [76, 56, 73, 9, 29, 4, 45], ⟨257, true, (23727/200000)⟩⟩, ⟨.polynomial 59, [78, 35, 67, 70, 28, 27, 40], ⟨46, true, (23681/200000)⟩⟩, ⟨.polynomial 60, [4, 37], ⟨489, true, (164473/1000000)⟩⟩, ⟨.polynomial 40, [13], ⟨123, true, (312219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 56, 23, 77, 2, 37, 7], ⟨467, true, (69633/500000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (69633/500000)⟩, ⟨123, true, (312219/1000000)⟩, ⟨489, true, (164473/1000000)⟩, ⟨46, true, (23681/200000)⟩, ⟨257, true, (23727/200000)⟩, ⟨256, true, (13627/100000)⟩, ⟨47, true, (68043/500000)⟩, ⟨148, true, (388647/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 22, 75, 78, 32, 5, 13], ⟨267, true, (17799/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [48, 40, 18, 77, 84, 74, 15], ⟨236, true, (126227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 69, 73, 0, 6, 12, 38], ⟨567, true, (139303/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [48, 24, 73, 74, 37, 9, 19], ⟨67, true, (71181/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [48, 41, 73, 16, 84, 22, 81], ⟨17, true, (62353/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [48, 13, 40, 72, 14, 64, 61], ⟨569, true, (202707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [49, 64, 39, 17, 15, 65, 62], ⟨579, true, (7773/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [49, 64, 40, 17, 73, 67, 14], ⟨478, true, (50681/250000)⟩⟩]
def state44 : List Endpoint := [⟨478, true, (50681/250000)⟩, ⟨579, true, (7773/62500)⟩, ⟨569, true, (202707/1000000)⟩, ⟨17, true, (62353/500000)⟩, ⟨67, true, (71181/500000)⟩, ⟨567, true, (139303/1000000)⟩, ⟨236, true, (126227/1000000)⟩, ⟨267, true, (17799/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨478, true, (50681/250000)⟩, ⟨579, true, (7773/62500)⟩, ⟨569, true, (202707/1000000)⟩, ⟨17, true, (62353/500000)⟩, ⟨67, true, (71181/500000)⟩, ⟨567, true, (139303/1000000)⟩, ⟨236, true, (126227/1000000)⟩, ⟨267, true, (17799/125000)⟩, ⟨467, true, (69633/500000)⟩, ⟨123, true, (312219/1000000)⟩, ⟨489, true, (164473/1000000)⟩, ⟨239, true, (101539/250000)⟩, ⟨26, true, (1071/10000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 86, 89, 90, 91] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [19, 28, 29, 31, 9, 6, 11], ⟨237, true, (11009/50000)⟩⟩, ⟨.polynomial 61, [5, 48, 29], ⟨69, true, (164181/500000)⟩⟩, ⟨.polynomial 46, [8, 45, 43], ⟨234, true, (312227/1000000)⟩⟩, ⟨.polynomial 47, [2, 45, 38], ⟨239, true, (20309/50000)⟩⟩, ⟨.polynomial 63, [11, 46, 32], ⟨269, true, (41049/125000)⟩⟩, ⟨.polynomial 48, [43, 42, 10], ⟨357, true, (325303/1000000)⟩⟩, ⟨.polynomial 49, [44, 42, 8], ⟨359, true, (388707/1000000)⟩⟩, ⟨.polynomial 66, [40, 15, 38], ⟨146, true, (162633/500000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (162633/500000)⟩, ⟨359, true, (388707/1000000)⟩, ⟨357, true, (325303/1000000)⟩, ⟨269, true, (41049/125000)⟩, ⟨239, true, (20309/50000)⟩, ⟨234, true, (312227/1000000)⟩, ⟨69, true, (164181/500000)⟩, ⟨237, true, (11009/50000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 53, [41, 8, 38], ⟨148, true, (97181/250000)⟩⟩, ⟨.polynomial 17, [53, 24, 26, 18, 52, 48, 30], ⟨256, true, (136273/1000000)⟩⟩, ⟨.polynomial 67, [60, 45, 59, 6, 24, 3, 37], ⟨257, true, (118647/1000000)⟩⟩, ⟨.polynomial 59, [62, 29, 54, 57, 23, 21, 33], ⟨46, true, (59207/500000)⟩⟩, ⟨.polynomial 40, [9], ⟨123, true, (312227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [39, 45, 16, 62, 1, 30, 5], ⟨467, true, (34817/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [39, 15, 61, 63, 26, 4, 9], ⟨267, true, (142393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [39, 33, 13, 63, 67, 60, 11], ⟨236, true, (126229/1000000)⟩⟩]
def state46 : List Endpoint := [⟨236, true, (126229/1000000)⟩, ⟨267, true, (142393/1000000)⟩, ⟨467, true, (34817/250000)⟩, ⟨123, true, (312227/1000000)⟩, ⟨46, true, (59207/500000)⟩, ⟨257, true, (118647/1000000)⟩, ⟨256, true, (136273/1000000)⟩, ⟨148, true, (97181/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨236, true, (126229/1000000)⟩, ⟨267, true, (142393/1000000)⟩, ⟨467, true, (34817/250000)⟩, ⟨123, true, (312227/1000000)⟩, ⟨257, true, (118647/1000000)⟩, ⟨148, true, (97181/250000)⟩, ⟨357, true, (325303/1000000)⟩, ⟨239, true, (20309/50000)⟩, ⟨137, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 5, 7, 10, 12, 29, 32, 35, 36, 39, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 62] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [12, 24, 26, 0, 4, 6, 9], ⟨567, true, (69653/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [12, 18, 9, 7, 24, 20, 6], ⟨478, true, (40551/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [12, 15, 16, 18, 5, 2, 9], ⟨237, true, (55047/250000)⟩⟩, ⟨.polynomial 47, [0, 28, 23], ⟨239, true, (101547/250000)⟩⟩, ⟨.polynomial 63, [5, 29, 17], ⟨269, true, (328393/1000000)⟩⟩, ⟨.polynomial 48, [27, 26, 4], ⟨357, true, (162653/500000)⟩⟩, ⟨.polynomial 66, [24, 8, 22], ⟨146, true, (81317/250000)⟩⟩, ⟨.polynomial 53, [25, 5, 22], ⟨148, true, (77751/200000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (77751/200000)⟩, ⟨146, true, (81317/250000)⟩, ⟨357, true, (162653/500000)⟩, ⟨269, true, (328393/1000000)⟩, ⟨239, true, (101547/250000)⟩, ⟨237, true, (55047/250000)⟩, ⟨478, true, (40551/200000)⟩, ⟨567, true, (69653/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-101547/250000),[])]
def factor2 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-77751/200000),[])]
def factor3 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-81317/250000),[])]
def factor4 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-328393/1000000),[])]
def factor5 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-162653/500000),[])]
def factor6 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
namespace CoordinateRelation7
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation7
def factor7 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (101547/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((101547/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (77751/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((77751/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (81317/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((81317/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (328393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((328393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (162653/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((162653/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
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

def terminalBox : Box := [((31/251),(7727/20000)), ((31/251),(470307/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((225949/500000),(156699/200000)), ((43301/200000),(27197/50000)), ((43301/200000),(525571/1000000)), ((56483/125000),(156699/200000)), ((163501/200000),1), ((31/251),(24387/50000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(7727/20000)⟩, ⟨1,1,false,(470307/1000000)⟩, ⟨2,11,false,(24387/50000)⟩, ⟨3,7,false,(551227/1000000)⟩, ⟨4,6,true,(225949/500000)⟩, ⟨5,8,false,(551189/1000000)⟩, ⟨6,8,false,(525571/1000000)⟩, ⟨7,7,false,(27197/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-64563888673/2510000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5938225187/50000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-1840630271/12550000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-422467/1562500000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-137494973/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4301559615157/50200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((311903079469/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-432486557833/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1474499251239/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-327/31250))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-271135104997/5020000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2092327981187/25100000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((111105153709/1255000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6629995099/100000000000))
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

def seeds : List Endpoint := [⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨24, false, (3096678190561/5020000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (740415404561/6275000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (5233500718741/10040000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,7,8) false (4154894559/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((4154894559/8000000000))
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
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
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
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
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
    cap_seed hs (0,2,4) true (3096678190561/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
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
    floor_seed hs (5,8,9) false (740415404561/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 true
              [(1,[10, 13]), (-1,[10]), (-1,[4, 13]), (-1,[11, 12]), (1,[4, 11]), (1,[12])] ((-740415404561/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (5233500718741/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-5233500718741/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941541233/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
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
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (231896213/1260020000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-231896213/1260020000))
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
    floor_seed hs (0,2,8) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (1,[569, 234]), (-1,[369, 245]), (-1,[359, 246])]]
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
def rel : Relation := Relation.six 3 9 5 1 6 7
def clause : Clause := [[(-1,[156, 379]), (-1,[167, 359]), (1,[567, 139]), (-1,[157, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (8,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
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
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 9 0 2 5 7
def clause : Clause := [[(-1,[25, 379]), (1,[257, 39]), (-1,[57, 239]), (-1,[27, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [80, 59, 77, 63, 20], ⟨123, true, (983/8000)⟩⟩, ⟨.polynomial 1, [53, 45, 50, 48, 8], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 2, [49, 42, 48, 45, 7], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [54, 32, 46, 40, 9], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 4, [55, 29, 48, 37, 6], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 5, [80, 43, 69, 67, 13], ⟨38, true, (4231/40000)⟩⟩, ⟨.polynomial 6, [73, 29, 70, 32, 20], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [64, 35, 60, 43, 16], ⟨489, true, (59029/500000)⟩⟩]
def state0 : List Endpoint := [⟨489, true, (59029/500000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (983/8000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 0, 72, 43, 25], ⟨589, true, (118079/1000000)⟩⟩, ⟨.polynomial 9, [63, 47, 62, 48, 20], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 10, [49, 88, 64, 84, 71, 81, 25], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 11, [37, 90, 78, 70, 80, 69, 21], ⟨16, true, (13943/100000)⟩⟩, ⟨.polynomial 12, [58, 68, 52, 72, 57, 70, 24], ⟨569, true, (68619/500000)⟩⟩, ⟨.polynomial 13, [47, 52, 40, 61, 46, 53, 17], ⟨467, true, (31743/250000)⟩⟩, ⟨.polynomial 14, [47, 52, 39, 62, 46, 53, 18], ⟨478, true, (157291/1000000)⟩⟩, ⟨.polynomial 15, [46, 54, 42, 60, 45, 55, 19], ⟨567, true, (53059/500000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (53059/500000)⟩, ⟨478, true, (157291/1000000)⟩, ⟨467, true, (31743/250000)⟩, ⟨569, true, (68619/500000)⟩, ⟨16, true, (13943/100000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (118079/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 85, 81, 42, 82, 41, 16], ⟨67, true, (51301/500000)⟩⟩, ⟨.polynomial 17, [80, 44, 76, 59, 16, 3, 24], ⟨267, true, (104279/1000000)⟩⟩, ⟨.polynomial 18, [96, 8, 89, 71, 94, 9, 31], ⟨257, true, (27521/250000)⟩⟩, ⟨.polynomial 19, [7, 86, 45], ⟨18, true, (32543/100000)⟩⟩, ⟨.polynomial 20, [3, 87, 42], ⟨78, true, (144301/500000)⟩⟩, ⟨.polynomial 21, [4, 86, 42], ⟨69, true, (144301/500000)⟩⟩, ⟨.polynomial 22, [11, 76, 61], ⟨239, true, (32543/100000)⟩⟩, ⟨.polynomial 23, [5, 78, 45], ⟨278, true, (290279/1000000)⟩⟩]
def state2 : List Endpoint := [⟨278, true, (290279/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (144301/500000)⟩, ⟨78, true, (144301/500000)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (27521/250000)⟩, ⟨267, true, (104279/1000000)⟩, ⟨67, true, (51301/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [74, 66, 10], ⟨347, true, (78243/250000)⟩⟩, ⟨.polynomial 25, [71, 67, 9], ⟨357, true, (146059/500000)⟩⟩, ⟨.polynomial 26, [72, 66, 13], ⟨359, true, (161619/500000)⟩⟩, ⟨.polynomial 27, [24, 68, 53], ⟨138, true, (306173/1000000)⟩⟩, ⟨.polynomial 28, [23, 67, 52], ⟨139, true, (306173/1000000)⟩⟩, ⟨.polynomial 29, [70, 69, 22], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 30, [63, 16, 57], ⟨146, true, (78243/250000)⟩⟩, ⟨.polynomial 31, [64, 16, 56], ⟨148, true, (343291/1000000)⟩⟩]
def state3 : List Endpoint := [⟨148, true, (343291/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (161619/500000)⟩, ⟨357, true, (146059/500000)⟩, ⟨347, true, (78243/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 16, 59], ⟨156, true, (146059/500000)⟩⟩, ⟨.polynomial 33, [58, 57, 23], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 34, [97], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 35, [107], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 36, [83], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [51, 63, 104, 25, 105, 50], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [52, 64, 105, 26, 111, 75, 74], ⟨456, true, (27003/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [53, 65, 106, 27, 103, 5], ⟨689, true, (123529/1000000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (123529/1000000)⟩, ⟨456, true, (27003/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (146059/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨689, true, (123529/1000000)⟩, ⟨456, true, (27003/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨156, true, (146059/500000)⟩, ⟨148, true, (343291/1000000)⟩, ⟨146, true, (78243/250000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (161619/500000)⟩, ⟨357, true, (146059/500000)⟩, ⟨347, true, (78243/250000)⟩, ⟨278, true, (290279/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (144301/500000)⟩, ⟨78, true, (144301/500000)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (27521/250000)⟩, ⟨67, true, (51301/500000)⟩, ⟨467, true, (31743/250000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 30, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 73, 75, 76, 77, 79, 80, 81, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 111, 113, 114, 115, 117, 118, 119, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 47, 78, 21, 82, 1, 56], ⟨457, true, (6763/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 1, 18, 80, 89, 77, 17], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [43, 25, 80, 20, 90, 78, 18], ⟨237, true, (169531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 70, 76, 1, 23, 16, 2], ⟨567, true, (134387/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [43, 63, 75, 1, 88, 28, 45], ⟨78, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [44, 64, 76, 2, 75, 14], ⟨789, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [43, 0, 77, 21, 91, 25, 86], ⟨17, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [43, 15, 34, 74, 19, 63, 60], ⟨569, true, (175211/1000000)⟩⟩]
def state5 : List Endpoint := [⟨569, true, (175211/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (134387/1000000)⟩, ⟨237, true, (169531/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨457, true, (6763/62500)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 63, 33, 22, 96, 95, 93], ⟨27, true, (13021/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [45, 64, 34, 23, 78, 44], ⟨357, false, (161597/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 65, 35, 24, 22, 66, 63], ⟨579, true, (117429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [46, 17, 38, 74, 77, 68, 18], ⟨468, true, (119557/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 66, 37, 25, 78, 69, 19], ⟨478, true, (176417/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [3, 9, 75, 76, 101, 99, 4], ⟨26, true, (53163/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [48, 6, 74, 77, 78, 24], ⟨136, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [49, 7, 75, 78, 51, 73, 41], ⟨146, false, (315391/500000)⟩⟩]
def state6 : List Endpoint := [⟨146, false, (315391/500000)⟩, ⟨136, true, (123529/1000000)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (176417/1000000)⟩, ⟨468, true, (119557/1000000)⟩, ⟨579, true, (117429/1000000)⟩, ⟨357, false, (161597/250000)⟩, ⟨27, true, (13021/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [48, 64, 77, 78, 20, 9, 35], ⟨16, true, (36751/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 69, 39, 72, 104, 102, 3], ⟨27, true, (53487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [49, 68, 5, 73, 87, 53, 46], ⟨357, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [50, 69, 6, 74, 87, 30], ⟨137, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [50, 67, 69, 72, 25, 18, 36], ⟨237, true, (48023/250000)⟩⟩, ⟨.polynomial 37, [102, 14, 75], ⟨15, true, (303661/1000000)⟩⟩, ⟨.polynomial 38, [103, 100, 11], ⟨59, true, (303429/1000000)⟩⟩, ⟨.polynomial 39, [6, 102, 74], ⟨18, true, (73951/200000)⟩⟩]
def state7 : List Endpoint := [⟨18, true, (73951/200000)⟩, ⟨59, true, (303429/1000000)⟩, ⟨15, true, (303661/1000000)⟩, ⟨237, true, (48023/250000)⟩, ⟨137, true, (123529/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (36751/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [22, 97, 91], ⟨234, true, (303661/1000000)⟩⟩, ⟨.polynomial 41, [4, 96, 84], ⟨239, true, (94523/250000)⟩⟩, ⟨.polynomial 42, [89, 88, 22], ⟨357, true, (320387/1000000)⟩⟩, ⟨.polynomial 43, [90, 87, 19], ⟨359, true, (361211/1000000)⟩⟩, ⟨.polynomial 44, [13, 89, 79], ⟨138, true, (309529/1000000)⟩⟩, ⟨.polynomial 45, [9, 88, 78], ⟨139, true, (309529/1000000)⟩⟩, ⟨.polynomial 46, [91, 90, 30], ⟨389, true, (309529/1000000)⟩⟩, ⟨.polynomial 47, [86, 18, 81], ⟨148, true, (362417/1000000)⟩⟩]
def state8 : List Endpoint := [⟨148, true, (362417/1000000)⟩, ⟨389, true, (309529/1000000)⟩, ⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (320387/1000000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨148, true, (362417/1000000)⟩, ⟨389, true, (309529/1000000)⟩, ⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (320387/1000000)⟩, ⟨239, true, (94523/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (73951/200000)⟩, ⟨59, true, (303429/1000000)⟩, ⟨15, true, (303661/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (36751/200000)⟩, ⟨26, true, (53163/500000)⟩, ⟨468, true, (119557/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨567, true, (134387/1000000)⟩, ⟨457, true, (6763/62500)⟩, ⟨456, true, (27003/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨146, true, (78243/250000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨139, false, (28640366379537/50200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (20428164620463/50200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 18, 20, 25, 26, 27, 28, 31, 33, 34, 35, 36, 37, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [52, 19, 50], ⟨156, true, (320387/1000000)⟩⟩, ⟨.polynomial 49, [49, 48, 18], ⟨189, true, (309529/1000000)⟩⟩, ⟨.polynomial 1, [69, 5, 66, 64, 36], ⟨358, true, (29313/250000)⟩⟩, ⟨.polynomial 2, [65, 61, 64, 5, 35], ⟨136, true, (123943/1000000)⟩⟩, ⟨.polynomial 50, [68, 58, 67, 59, 27], ⟨489, true, (151941/1000000)⟩⟩, ⟨.polynomial 51, [2, 59, 9, 60, 28], ⟨589, true, (29083/200000)⟩⟩, ⟨.polynomial 3, [72, 57, 8, 62, 39], ⟨149, true, (29313/250000)⟩⟩, ⟨.polynomial 4, [73, 55, 10, 60, 36], ⟨137, true, (123943/1000000)⟩⟩]
def state9 : List Endpoint := [⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨589, true, (29083/200000)⟩, ⟨489, true, (151941/1000000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨189, true, (309529/1000000)⟩, ⟨156, true, (320387/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [90, 9, 83, 82, 43], ⟨38, true, (27323/250000)⟩⟩, ⟨.polynomial 6, [86, 7, 84, 58, 49], ⟨689, true, (123943/1000000)⟩⟩, ⟨.polynomial 9, [79, 11, 78, 67, 47], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 52, [91, 3, 31, 35, 90, 77, 44], ⟨47, true, (26821/200000)⟩⟩, ⟨.polynomial 53, [85, 8, 33, 37, 83, 74, 46], ⟨256, true, (4143/31250)⟩⟩, ⟨.polynomial 13, [39, 70, 63, 76, 66, 71, 44], ⟨467, true, (13251/100000)⟩⟩, ⟨.polynomial 54, [95, 64, 24, 74, 38, 33, 47], ⟨67, true, (4121/31250)⟩⟩, ⟨.polynomial 17, [22, 65, 87, 75, 40, 1, 49], ⟨267, true, (5251/40000)⟩⟩]
def state10 : List Endpoint := [⟨267, true, (5251/40000)⟩, ⟨67, true, (4121/31250)⟩, ⟨467, true, (13251/100000)⟩, ⟨256, true, (4143/31250)⟩, ⟨47, true, (26821/200000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨689, true, (123943/1000000)⟩, ⟨38, true, (27323/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [101, 6, 87, 91, 30, 11, 51], ⟨46, true, (116737/1000000)⟩⟩, ⟨.polynomial 18, [101, 6, 96, 85, 29, 11, 56], ⟨257, true, (116053/1000000)⟩⟩, ⟨.polynomial 20, [3, 95, 64], ⟨78, true, (19867/62500)⟩⟩, ⟨.polynomial 21, [4, 95, 64], ⟨69, true, (19867/62500)⟩⟩, ⟨.polynomial 23, [4, 90, 66], ⟨278, true, (12691/40000)⟩⟩, ⟨.polynomial 56, [5, 90, 66], ⟨269, true, (12691/40000)⟩⟩, ⟨.polynomial 24, [87, 82, 8], ⟨347, true, (31851/100000)⟩⟩, ⟨.polynomial 27, [19, 82, 72], ⟨138, true, (309943/1000000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (309943/1000000)⟩, ⟨347, true, (31851/100000)⟩, ⟨269, true, (12691/40000)⟩, ⟨278, true, (12691/40000)⟩, ⟨69, true, (19867/62500)⟩, ⟨78, true, (19867/62500)⟩, ⟨257, true, (116053/1000000)⟩, ⟨46, true, (116737/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 28, [16, 81, 71], ⟨139, true, (309943/1000000)⟩⟩, ⟨.polynomial 29, [84, 83, 15], ⟨389, true, (309943/1000000)⟩⟩, ⟨.polynomial 30, [79, 12, 76], ⟨146, true, (31851/100000)⟩⟩, ⟨.polynomial 33, [75, 74, 16], ⟨189, true, (309943/1000000)⟩⟩, ⟨.polynomial 57, [28, 55], ⟨489, true, (38343/250000)⟩⟩, ⟨.polynomial 34, [36], ⟨123, true, (303661/1000000)⟩⟩, ⟨.polynomial 35, [40], ⟨13, true, (303661/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [74, 84, 47, 19, 40, 85, 82], ⟨579, true, (118989/1000000)⟩⟩]
def state12 : List Endpoint := [⟨579, true, (118989/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨489, true, (38343/250000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨146, true, (31851/100000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 84, 48, 111, 15, 53, 5], ⟨467, true, (138903/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [74, 1, 109, 112, 47, 20, 11], ⟨267, true, (559/4000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [74, 83, 111, 47, 109, 6], ⟨689, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [53, 81, 112, 20, 115, 55, 90], ⟨456, true, (54287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 1, 16, 113, 122, 110, 42], ⟨236, true, (123249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [76, 26, 113, 18, 123, 111, 43], ⟨237, true, (24549/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [76, 103, 109, 1, 20, 43, 58], ⟨567, true, (139211/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [76, 96, 108, 1, 121, 30, 78], ⟨78, false, (317009/500000)⟩⟩]
def state13 : List Endpoint := [⟨78, false, (317009/500000)⟩, ⟨567, true, (139211/1000000)⟩, ⟨237, true, (24549/125000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (54287/500000)⟩, ⟨689, true, (61997/500000)⟩, ⟨267, true, (559/4000)⟩, ⟨467, true, (138903/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨78, false, (317009/500000)⟩, ⟨567, true, (139211/1000000)⟩, ⟨237, true, (24549/125000)⟩, ⟨236, true, (123249/1000000)⟩, ⟨456, true, (54287/500000)⟩, ⟨689, true, (61997/500000)⟩, ⟨267, true, (559/4000)⟩, ⟨467, true, (138903/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨489, true, (38343/250000)⟩, ⟨146, true, (31851/100000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨347, true, (31851/100000)⟩, ⟨278, true, (12691/40000)⟩, ⟨78, true, (19867/62500)⟩, ⟨47, true, (26821/200000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨156, true, (320387/1000000)⟩, ⟨148, true, (362417/1000000)⟩, ⟨359, true, (361211/1000000)⟩, ⟨357, true, (320387/1000000)⟩, ⟨239, true, (94523/250000)⟩, ⟨18, true, (73951/200000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨468, true, (119557/1000000)⟩, ⟨457, true, (6763/62500)⟩, ⟨69, false, (1297/2000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 28, 32, 33, 36, 37, 39, 40, 44, 45, 46, 48, 51, 52, 55, 60, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [44, 63, 74, 2, 73, 12], ⟨789, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [44, 32, 76, 77, 31, 19, 18], ⟨67, true, (70257/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [44, 1, 76, 18, 88, 30, 84], ⟨17, true, (30591/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [44, 14, 24, 73, 28, 63, 60], ⟨569, true, (38093/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [45, 63, 23, 19, 29, 64, 61], ⟨579, true, (60729/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [45, 28, 26, 72, 74, 66, 29], ⟨468, true, (60793/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [46, 64, 25, 32, 75, 67, 30], ⟨478, true, (4787/25000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [36, 8, 73, 74, 96, 94, 37], ⟨26, true, (107069/1000000)⟩⟩]
def state14 : List Endpoint := [⟨26, true, (107069/1000000)⟩, ⟨478, true, (4787/25000)⟩, ⟨468, true, (60793/500000)⟩, ⟨579, true, (60729/500000)⟩, ⟨569, true, (38093/200000)⟩, ⟨17, true, (30591/250000)⟩, ⟨67, true, (70257/500000)⟩, ⟨789, true, (61997/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [47, 4, 72, 75, 76, 21], ⟨136, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [48, 5, 73, 76, 50, 71, 29], ⟨146, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [48, 62, 75, 76, 18, 7, 38], ⟨16, true, (199127/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 67, 18, 70, 99, 97, 3], ⟨27, true, (21419/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [49, 66, 5, 71, 84, 52, 34], ⟨357, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [50, 67, 6, 72, 84, 27], ⟨137, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [50, 65, 67, 70, 23, 17, 41], ⟨237, true, (105509/500000)⟩⟩, ⟨.polynomial 37, [98, 12, 73], ⟨15, true, (77091/250000)⟩⟩]
def state15 : List Endpoint := [⟨15, true, (77091/250000)⟩, ⟨237, true, (105509/500000)⟩, ⟨137, true, (61997/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (199127/1000000)⟩, ⟨146, false, (630251/1000000)⟩, ⟨136, true, (61997/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 39, [5, 97, 71], ⟨18, true, (385127/1000000)⟩⟩, ⟨.polynomial 58, [15, 97, 68], ⟨69, true, (163257/500000)⟩⟩, ⟨.polynomial 59, [16, 99, 70], ⟨78, true, (163257/500000)⟩⟩, ⟨.polynomial 40, [22, 95, 89], ⟨234, true, (309249/1000000)⟩⟩, ⟨.polynomial 41, [5, 94, 83], ⟨239, true, (198509/500000)⟩⟩, ⟨.polynomial 60, [27, 95, 72], ⟨269, true, (1303/4000)⟩⟩, ⟨.polynomial 61, [28, 97, 74], ⟨278, true, (1303/4000)⟩⟩, ⟨.polynomial 62, [93, 89, 30], ⟨347, true, (324903/1000000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (324903/1000000)⟩, ⟨278, true, (1303/4000)⟩, ⟨269, true, (1303/4000)⟩, ⟨239, true, (198509/500000)⟩, ⟨234, true, (309249/1000000)⟩, ⟨78, true, (163257/500000)⟩, ⟨69, true, (163257/500000)⟩, ⟨18, true, (385127/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [91, 90, 25], ⟨357, true, (325211/1000000)⟩⟩, ⟨.polynomial 43, [92, 89, 21], ⟨359, true, (75293/200000)⟩⟩, ⟨.polynomial 44, [17, 91, 81], ⟨138, true, (154997/500000)⟩⟩, ⟨.polynomial 45, [13, 90, 80], ⟨139, true, (154997/500000)⟩⟩, ⟨.polynomial 46, [93, 92, 33], ⟨389, true, (154997/500000)⟩⟩, ⟨.polynomial 63, [88, 36, 85], ⟨146, true, (324903/1000000)⟩⟩, ⟨.polynomial 47, [89, 23, 84], ⟨148, true, (9437/25000)⟩⟩, ⟨.polynomial 48, [89, 32, 87], ⟨156, true, (325211/1000000)⟩⟩]
def state17 : List Endpoint := [⟨156, true, (325211/1000000)⟩, ⟨148, true, (9437/25000)⟩, ⟨146, true, (324903/1000000)⟩, ⟨389, true, (154997/500000)⟩, ⟨139, true, (154997/500000)⟩, ⟨138, true, (154997/500000)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (325211/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨156, true, (325211/1000000)⟩, ⟨148, true, (9437/25000)⟩, ⟨146, true, (324903/1000000)⟩, ⟨389, true, (154997/500000)⟩, ⟨139, true, (154997/500000)⟩, ⟨138, true, (154997/500000)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (325211/1000000)⟩, ⟨347, true, (324903/1000000)⟩, ⟨278, true, (1303/4000)⟩, ⟨269, true, (1303/4000)⟩, ⟨239, true, (198509/500000)⟩, ⟨234, true, (309249/1000000)⟩, ⟨78, true, (163257/500000)⟩, ⟨69, true, (163257/500000)⟩, ⟨18, true, (385127/1000000)⟩, ⟨15, true, (77091/250000)⟩, ⟨237, true, (105509/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (199127/1000000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨468, true, (60793/500000)⟩, ⟨579, true, (60729/500000)⟩, ⟨17, true, (30591/250000)⟩, ⟨67, true, (70257/500000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨456, true, (54287/500000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨489, true, (38343/250000)⟩, ⟨457, true, (6763/62500)⟩, ⟨69, false, (1297/2000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 26, 27, 29, 30, 31, 32, 36, 40, 41, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 49, [54, 53, 26], ⟨189, true, (154997/500000)⟩⟩, ⟨.polynomial 1, [73, 6, 70, 69, 42], ⟨358, true, (117317/1000000)⟩⟩, ⟨.polynomial 2, [70, 66, 69, 6, 41], ⟨136, true, (124001/1000000)⟩⟩, ⟨.polynomial 51, [1, 63, 9, 64, 37], ⟨589, true, (150071/1000000)⟩⟩, ⟨.polynomial 3, [75, 61, 8, 66, 44], ⟨149, true, (117317/1000000)⟩⟩, ⟨.polynomial 4, [76, 59, 10, 64, 42], ⟨137, true, (124001/1000000)⟩⟩, ⟨.polynomial 5, [91, 9, 85, 84, 48], ⟨38, true, (21869/200000)⟩⟩, ⟨.polynomial 6, [88, 6, 86, 62, 54], ⟨689, true, (124001/1000000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (124001/1000000)⟩, ⟨38, true, (21869/200000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨589, true, (150071/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨189, true, (154997/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [82, 11, 81, 71, 52], ⟨789, true, (124001/1000000)⟩⟩, ⟨.polynomial 52, [93, 3, 41, 38, 92, 80, 49], ⟨47, true, (68581/500000)⟩⟩, ⟨.polynomial 53, [87, 7, 38, 40, 86, 78, 51], ⟨256, true, (67911/500000)⟩⟩, ⟨.polynomial 55, [99, 3, 87, 90, 32, 42, 53], ⟨46, true, (29263/250000)⟩⟩, ⟨.polynomial 18, [99, 3, 95, 85, 31, 8, 58], ⟨257, true, (58327/500000)⟩⟩, ⟨.polynomial 27, [10, 78, 68], ⟨138, true, (310001/1000000)⟩⟩, ⟨.polynomial 28, [8, 77, 67], ⟨139, true, (310001/1000000)⟩⟩, ⟨.polynomial 29, [80, 79, 7], ⟨389, true, (310001/1000000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (310001/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨257, true, (58327/500000)⟩, ⟨46, true, (29263/250000)⟩, ⟨256, true, (67911/500000)⟩, ⟨47, true, (68581/500000)⟩, ⟨789, true, (124001/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [70, 69, 7], ⟨189, true, (310001/1000000)⟩⟩, ⟨.polynomial 57, [18, 52], ⟨489, true, (159747/1000000)⟩⟩, ⟨.polynomial 34, [30], ⟨123, true, (309249/1000000)⟩⟩, ⟨.polynomial 35, [35], ⟨13, true, (77091/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 78, 44, 103, 8, 48, 22], ⟨467, true, (140251/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 44, 101, 104, 42, 10, 31], ⟨267, true, (28387/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [69, 77, 103, 42, 101, 5], ⟨689, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [56, 74, 103, 48, 107, 51, 83], ⟨457, true, (108289/1000000)⟩⟩]
def state20 : List Endpoint := [⟨457, true, (108289/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨267, true, (28387/200000)⟩, ⟨467, true, (140251/1000000)⟩, ⟨13, true, (77091/250000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (159747/1000000)⟩, ⟨189, true, (310001/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [51, 76, 105, 49, 108, 0, 85], ⟨456, true, (27149/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [71, 2, 39, 106, 114, 103, 36], ⟨236, true, (125257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [71, 96, 102, 0, 13, 33, 2], ⟨567, true, (70017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [71, 90, 101, 44, 112, 20, 73], ⟨78, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [72, 91, 102, 45, 101, 12], ⟨789, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [72, 51, 104, 105, 48, 19, 42], ⟨67, true, (569/4000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [72, 1, 104, 39, 116, 45, 112], ⟨17, true, (30999/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [72, 33, 28, 101, 37, 91, 88], ⟨569, true, (49519/250000)⟩⟩]
def state21 : List Endpoint := [⟨569, true, (49519/250000)⟩, ⟨17, true, (30999/250000)⟩, ⟨67, true, (569/4000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨567, true, (70017/500000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (27149/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨569, true, (49519/250000)⟩, ⟨17, true, (30999/250000)⟩, ⟨67, true, (569/4000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨567, true, (70017/500000)⟩, ⟨236, true, (125257/1000000)⟩, ⟨456, true, (27149/250000)⟩, ⟨457, true, (108289/1000000)⟩, ⟨689, true, (62001/500000)⟩, ⟨267, true, (28387/200000)⟩, ⟨467, true, (140251/1000000)⟩, ⟨13, true, (77091/250000)⟩, ⟨123, true, (309249/1000000)⟩, ⟨489, true, (159747/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨156, true, (325211/1000000)⟩, ⟨148, true, (9437/25000)⟩, ⟨359, true, (75293/200000)⟩, ⟨357, true, (325211/1000000)⟩, ⟨347, true, (324903/1000000)⟩, ⟨239, true, (198509/500000)⟩, ⟨18, true, (385127/1000000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 26, 27, 29, 30, 32, 33, 38, 39, 40, 43, 47, 50, 51, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [37, 53, 17, 25, 23, 54, 51], ⟨579, true, (30769/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [37, 22, 20, 62, 64, 56, 23], ⟨468, true, (7699/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 54, 19, 26, 65, 57, 24], ⟨478, true, (24819/125000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [31, 8, 63, 64, 84, 82, 32], ⟨26, true, (107099/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [39, 4, 62, 65, 66, 19], ⟨136, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [40, 5, 63, 66, 42, 61, 23], ⟨146, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [40, 52, 65, 66, 18, 7, 33], ⟨16, true, (203769/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 57, 18, 60, 87, 85, 3], ⟨27, true, (1071/10000)⟩⟩]
def state22 : List Endpoint := [⟨27, true, (1071/10000)⟩, ⟨16, true, (203769/1000000)⟩, ⟨146, false, (630243/1000000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩, ⟨478, true, (24819/125000)⟩, ⟨468, true, (7699/62500)⟩, ⟨579, true, (30769/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [41, 56, 5, 61, 74, 44, 28], ⟨357, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [42, 57, 6, 62, 74, 25], ⟨137, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [42, 55, 57, 60, 23, 16, 36], ⟨237, true, (5429/25000)⟩⟩, ⟨.polynomial 37, [87, 12, 63], ⟨15, true, (77499/250000)⟩⟩, ⟨.polynomial 39, [5, 86, 61], ⟨18, true, (389769/1000000)⟩⟩, ⟨.polynomial 58, [15, 86, 58], ⟨69, true, (1313/4000)⟩⟩, ⟨.polynomial 59, [16, 88, 60], ⟨78, true, (1313/4000)⟩⟩, ⟨.polynomial 40, [21, 84, 79], ⟨234, true, (311257/1000000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (311257/1000000)⟩, ⟨78, true, (1313/4000)⟩, ⟨69, true, (1313/4000)⟩, ⟨18, true, (389769/1000000)⟩, ⟨15, true, (77499/250000)⟩, ⟨237, true, (5429/25000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [5, 83, 73], ⟨239, true, (10079/25000)⟩⟩, ⟨.polynomial 60, [27, 84, 62], ⟨269, true, (65587/200000)⟩⟩, ⟨.polynomial 61, [28, 86, 64], ⟨278, true, (65587/200000)⟩⟩, ⟨.polynomial 62, [83, 79, 30], ⟨347, true, (326251/1000000)⟩⟩, ⟨.polynomial 42, [81, 80, 25], ⟨357, true, (163017/500000)⟩⟩, ⟨.polynomial 43, [82, 79, 21], ⟨359, true, (96019/250000)⟩⟩, ⟨.polynomial 63, [75, 33, 72], ⟨146, true, (326251/1000000)⟩⟩, ⟨.polynomial 47, [76, 20, 71], ⟨148, true, (48069/125000)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (48069/125000)⟩, ⟨146, true, (326251/1000000)⟩, ⟨359, true, (96019/250000)⟩, ⟨357, true, (163017/500000)⟩, ⟨347, true, (326251/1000000)⟩, ⟨278, true, (65587/200000)⟩, ⟨269, true, (65587/200000)⟩, ⟨239, true, (10079/25000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [76, 29, 74], ⟨156, true, (163017/500000)⟩⟩, ⟨.polynomial 52, [102, 15, 33, 37, 101, 90, 61], ⟨47, true, (137771/1000000)⟩⟩, ⟨.polynomial 53, [96, 21, 33, 39, 95, 88, 63], ⟨256, true, (68261/500000)⟩⟩, ⟨.polynomial 64, [106, 84, 103, 10, 19, 5, 71], ⟨257, true, (117683/1000000)⟩⟩, ⟨.polynomial 55, [108, 37, 97, 100, 24, 42, 66], ⟨46, true, (117837/1000000)⟩⟩, ⟨.polynomial 57, [5, 60], ⟨489, true, (8137/50000)⟩⟩, ⟨.polynomial 34, [14], ⟨123, true, (311257/1000000)⟩⟩, ⟨.polynomial 35, [19], ⟨13, true, (77499/250000)⟩⟩]
def state25 : List Endpoint := [⟨13, true, (77499/250000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨489, true, (8137/50000)⟩, ⟨46, true, (117837/1000000)⟩, ⟨257, true, (117683/1000000)⟩, ⟨256, true, (68261/500000)⟩, ⟨47, true, (137771/1000000)⟩, ⟨156, true, (163017/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨13, true, (77499/250000)⟩, ⟨123, true, (311257/1000000)⟩, ⟨489, true, (8137/50000)⟩, ⟨46, true, (117837/1000000)⟩, ⟨257, true, (117683/1000000)⟩, ⟨256, true, (68261/500000)⟩, ⟨47, true, (137771/1000000)⟩, ⟨156, true, (163017/500000)⟩, ⟨148, true, (48069/125000)⟩, ⟨146, true, (326251/1000000)⟩, ⟨359, true, (96019/250000)⟩, ⟨357, true, (163017/500000)⟩, ⟨347, true, (326251/1000000)⟩, ⟨278, true, (65587/200000)⟩, ⟨269, true, (65587/200000)⟩, ⟨239, true, (10079/25000)⟩, ⟨78, true, (1313/4000)⟩, ⟨69, true, (1313/4000)⟩, ⟨18, true, (389769/1000000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩, ⟨468, true, (7699/62500)⟩, ⟨579, true, (30769/250000)⟩, ⟨17, true, (30999/250000)⟩, ⟨67, true, (569/4000)⟩, ⟨789, true, (62001/500000)⟩, ⟨78, false, (634011/1000000)⟩, ⟨456, true, (27149/250000)⟩, ⟨689, true, (62001/500000)⟩, ⟨69, false, (1297/2000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 23, 24, 27, 28, 30, 31, 33, 34, 35, 36, 39, 41, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 52, 26, 74, 3, 30, 9], ⟨467, true, (17571/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [43, 26, 72, 75, 24, 6, 15], ⟨267, true, (142363/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 47, 73, 29, 77, 32, 56], ⟨457, true, (27073/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [32, 49, 75, 30, 78, 0, 58], ⟨456, true, (108597/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [45, 35, 21, 76, 83, 73, 19], ⟨236, true, (125909/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 68, 72, 0, 9, 16, 2], ⟨567, true, (140297/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 30, 72, 73, 27, 12, 22], ⟨67, true, (17823/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [45, 35, 72, 20, 83, 25, 80], ⟨17, true, (15561/125000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (15561/125000)⟩, ⟨67, true, (17823/125000)⟩, ⟨567, true, (140297/1000000)⟩, ⟨236, true, (125909/1000000)⟩, ⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨267, true, (142363/1000000)⟩, ⟨467, true, (17571/125000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [45, 17, 30, 71, 18, 62, 59], ⟨569, true, (40269/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [46, 62, 28, 21, 19, 63, 60], ⟨579, true, (30971/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [46, 17, 32, 70, 72, 65, 18], ⟨468, true, (61967/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 63, 30, 22, 73, 66, 19], ⟨478, true, (4029/20000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [32, 6, 71, 72, 91, 89, 33], ⟨26, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [48, 59, 71, 72, 13, 5, 31], ⟨16, true, (25651/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [48, 59, 61, 64, 15, 9, 29], ⟨237, true, (27399/125000)⟩⟩, ⟨.polynomial 37, [89, 7, 67], ⟨15, true, (38811/125000)⟩⟩]
def state27 : List Endpoint := [⟨15, true, (38811/125000)⟩, ⟨237, true, (27399/125000)⟩, ⟨16, true, (25651/125000)⟩, ⟨26, true, (1071/10000)⟩, ⟨478, true, (4029/20000)⟩, ⟨468, true, (61967/500000)⟩, ⟨579, true, (30971/250000)⟩, ⟨569, true, (40269/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [2, 88, 65], ⟨18, true, (48901/125000)⟩⟩, ⟨.polynomial 58, [10, 88, 62], ⟨69, true, (41073/125000)⟩⟩, ⟨.polynomial 59, [11, 90, 64], ⟨78, true, (41073/125000)⟩⟩, ⟨.polynomial 40, [14, 86, 82], ⟨234, true, (311909/1000000)⟩⟩, ⟨.polynomial 41, [5, 85, 76], ⟨239, true, (50649/125000)⟩⟩, ⟨.polynomial 60, [19, 86, 66], ⟨269, true, (328363/1000000)⟩⟩, ⟨.polynomial 61, [20, 88, 68], ⟨278, true, (328363/1000000)⟩⟩, ⟨.polynomial 62, [86, 82, 22], ⟨347, true, (40821/125000)⟩⟩]
def state28 : List Endpoint := [⟨347, true, (40821/125000)⟩, ⟨278, true, (328363/1000000)⟩, ⟨269, true, (328363/1000000)⟩, ⟨239, true, (50649/125000)⟩, ⟨234, true, (311909/1000000)⟩, ⟨78, true, (41073/125000)⟩, ⟨69, true, (41073/125000)⟩, ⟨18, true, (48901/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [84, 83, 18], ⟨357, true, (326297/1000000)⟩⟩, ⟨.polynomial 43, [85, 82, 16], ⟨359, true, (77469/200000)⟩⟩, ⟨.polynomial 63, [79, 25, 76], ⟨146, true, (40821/125000)⟩⟩, ⟨.polynomial 47, [80, 15, 75], ⟨148, true, (7749/20000)⟩⟩, ⟨.polynomial 48, [80, 22, 78], ⟨156, true, (326297/1000000)⟩⟩, ⟨.polynomial 52, [104, 48, 26, 29, 103, 93, 65], ⟨47, true, (68987/500000)⟩⟩, ⟨.polynomial 53, [98, 52, 26, 31, 97, 91, 67], ⟨256, true, (136771/1000000)⟩⟩, ⟨.polynomial 64, [108, 87, 105, 10, 52, 5, 75], ⟨257, true, (7397/62500)⟩⟩]
def state29 : List Endpoint := [⟨257, true, (7397/62500)⟩, ⟨256, true, (136771/1000000)⟩, ⟨47, true, (68987/500000)⟩, ⟨156, true, (326297/1000000)⟩, ⟨148, true, (7749/20000)⟩, ⟨146, true, (40821/125000)⟩, ⟨359, true, (77469/200000)⟩, ⟨357, true, (326297/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨257, true, (7397/62500)⟩, ⟨256, true, (136771/1000000)⟩, ⟨47, true, (68987/500000)⟩, ⟨156, true, (326297/1000000)⟩, ⟨148, true, (7749/20000)⟩, ⟨146, true, (40821/125000)⟩, ⟨359, true, (77469/200000)⟩, ⟨357, true, (326297/1000000)⟩, ⟨347, true, (40821/125000)⟩, ⟨278, true, (328363/1000000)⟩, ⟨269, true, (328363/1000000)⟩, ⟨239, true, (50649/125000)⟩, ⟨234, true, (311909/1000000)⟩, ⟨78, true, (41073/125000)⟩, ⟨69, true, (41073/125000)⟩, ⟨18, true, (48901/125000)⟩, ⟨15, true, (38811/125000)⟩, ⟨26, true, (1071/10000)⟩, ⟨468, true, (61967/500000)⟩, ⟨579, true, (30971/250000)⟩, ⟨17, true, (15561/125000)⟩, ⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨489, true, (8137/50000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨378, false, (4154894559/8000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 21, 22, 24, 28, 29, 34, 51, 53, 54, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 55, [74, 28, 63, 66, 17, 23, 34], ⟨46, true, (118203/1000000)⟩⟩, ⟨.polynomial 57, [5, 30], ⟨489, true, (81983/500000)⟩⟩, ⟨.polynomial 34, [14], ⟨123, true, (311909/1000000)⟩⟩, ⟨.polynomial 35, [19], ⟨13, true, (38811/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 52, 24, 74, 3, 25, 9], ⟨467, true, (28133/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [43, 24, 72, 75, 22, 6, 15], ⟨267, true, (142459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [43, 34, 20, 74, 81, 71, 17], ⟨236, true, (31531/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 66, 70, 0, 7, 14, 29], ⟨567, true, (35107/250000)⟩⟩]
def state30 : List Endpoint := [⟨567, true, (35107/250000)⟩, ⟨236, true, (31531/250000)⟩, ⟨267, true, (142459/1000000)⟩, ⟨467, true, (28133/200000)⟩, ⟨13, true, (38811/125000)⟩, ⟨123, true, (311909/1000000)⟩, ⟨489, true, (81983/500000)⟩, ⟨46, true, (118203/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [43, 26, 70, 71, 33, 10, 21], ⟨67, true, (7133/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [43, 36, 70, 18, 81, 24, 78], ⟨17, true, (124641/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [43, 15, 36, 69, 16, 60, 57], ⟨569, true, (50667/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 60, 35, 19, 17, 61, 58], ⟨579, true, (124231/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [44, 15, 38, 68, 70, 63, 16], ⟨468, true, (62121/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 61, 37, 20, 71, 64, 17], ⟨478, true, (25327/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [45, 56, 68, 69, 10, 4, 29], ⟨16, true, (51413/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [45, 56, 58, 61, 12, 8, 26], ⟨237, true, (109931/500000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (109931/500000)⟩, ⟨16, true, (51413/250000)⟩, ⟨478, true, (25327/125000)⟩, ⟨468, true, (62121/500000)⟩, ⟨579, true, (124231/1000000)⟩, ⟨569, true, (50667/250000)⟩, ⟨17, true, (124641/1000000)⟩, ⟨67, true, (7133/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 37, [86, 6, 64], ⟨15, true, (310641/1000000)⟩⟩, ⟨.polynomial 39, [2, 85, 62], ⟨18, true, (97913/250000)⟩⟩, ⟨.polynomial 58, [9, 85, 59], ⟨69, true, (16433/50000)⟩⟩, ⟨.polynomial 59, [10, 87, 61], ⟨78, true, (16433/50000)⟩⟩, ⟨.polynomial 40, [13, 83, 79], ⟨234, true, (78031/250000)⟩⟩, ⟨.polynomial 41, [5, 82, 73], ⟨239, true, (202931/500000)⟩⟩, ⟨.polynomial 60, [16, 83, 63], ⟨269, true, (328459/1000000)⟩⟩, ⟨.polynomial 61, [17, 85, 65], ⟨278, true, (328459/1000000)⟩⟩]
def state32 : List Endpoint := [⟨278, true, (328459/1000000)⟩, ⟨269, true, (328459/1000000)⟩, ⟨239, true, (202931/500000)⟩, ⟨234, true, (78031/250000)⟩, ⟨78, true, (16433/50000)⟩, ⟨69, true, (16433/50000)⟩, ⟨18, true, (97913/250000)⟩, ⟨15, true, (310641/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 62, [83, 79, 19], ⟨347, true, (65333/200000)⟩⟩, ⟨.polynomial 42, [81, 80, 17], ⟨357, true, (81607/250000)⟩⟩, ⟨.polynomial 43, [82, 79, 15], ⟨359, true, (97167/250000)⟩⟩, ⟨.polynomial 63, [76, 22, 73], ⟨146, true, (65333/200000)⟩⟩, ⟨.polynomial 47, [77, 14, 72], ⟨148, true, (48577/125000)⟩⟩, ⟨.polynomial 48, [77, 21, 75], ⟨156, true, (81607/250000)⟩⟩, ⟨.polynomial 52, [101, 54, 52, 26, 100, 90, 62], ⟨47, true, (27607/200000)⟩⟩, ⟨.polynomial 53, [95, 57, 52, 28, 94, 88, 64], ⟨256, true, (34213/250000)⟩⟩]
def state33 : List Endpoint := [⟨256, true, (34213/250000)⟩, ⟨47, true, (27607/200000)⟩, ⟨156, true, (81607/250000)⟩, ⟨148, true, (48577/125000)⟩, ⟨146, true, (65333/200000)⟩, ⟨359, true, (97167/250000)⟩, ⟨357, true, (81607/250000)⟩, ⟨347, true, (65333/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨256, true, (34213/250000)⟩, ⟨47, true, (27607/200000)⟩, ⟨156, true, (81607/250000)⟩, ⟨148, true, (48577/125000)⟩, ⟨146, true, (65333/200000)⟩, ⟨359, true, (97167/250000)⟩, ⟨357, true, (81607/250000)⟩, ⟨347, true, (65333/200000)⟩, ⟨278, true, (328459/1000000)⟩, ⟨269, true, (328459/1000000)⟩, ⟨239, true, (202931/500000)⟩, ⟨234, true, (78031/250000)⟩, ⟨78, true, (16433/50000)⟩, ⟨69, true, (16433/50000)⟩, ⟨18, true, (97913/250000)⟩, ⟨15, true, (310641/1000000)⟩, ⟨468, true, (62121/500000)⟩, ⟨579, true, (124231/1000000)⟩, ⟨17, true, (124641/1000000)⟩, ⟨489, true, (81983/500000)⟩, ⟨26, true, (1071/10000)⟩, ⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨189, false, (7435033310063787/12600200000000000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 22, 30, 49, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [69, 49, 66, 10, 24, 5, 38], ⟨257, true, (23721/200000)⟩⟩, ⟨.polynomial 55, [71, 28, 60, 63, 21, 20, 33], ⟨46, true, (7397/62500)⟩⟩, ⟨.polynomial 57, [5, 30], ⟨489, true, (164459/1000000)⟩⟩, ⟨.polynomial 34, [14], ⟨123, true, (78031/250000)⟩⟩, ⟨.polynomial 35, [19], ⟨13, true, (310641/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 50, 23, 71, 3, 26, 9], ⟨467, true, (140699/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [42, 23, 69, 72, 26, 6, 15], ⟨267, true, (35621/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [42, 34, 20, 71, 78, 68, 17], ⟨236, true, (31549/250000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (31549/250000)⟩, ⟨267, true, (35621/250000)⟩, ⟨467, true, (140699/1000000)⟩, ⟨13, true, (310641/1000000)⟩, ⟨123, true, (78031/250000)⟩, ⟨489, true, (164459/1000000)⟩, ⟨46, true, (7397/62500)⟩, ⟨257, true, (23721/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [42, 63, 67, 0, 7, 14, 30], ⟨567, true, (140483/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [42, 25, 67, 68, 33, 10, 21], ⟨67, true, (142679/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [42, 36, 67, 18, 78, 24, 75], ⟨17, true, (7793/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [42, 15, 36, 66, 16, 58, 55], ⟨569, true, (101597/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 58, 35, 19, 17, 59, 56], ⟨579, true, (124371/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [43, 15, 38, 65, 67, 61, 16], ⟨468, true, (62183/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [44, 59, 37, 20, 68, 62, 17], ⟨478, true, (101547/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [44, 54, 56, 58, 11, 7, 25], ⟨237, true, (220083/1000000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (220083/1000000)⟩, ⟨478, true, (101547/500000)⟩, ⟨468, true, (62183/500000)⟩, ⟨579, true, (124371/1000000)⟩, ⟨569, true, (101597/500000)⟩, ⟨17, true, (7793/62500)⟩, ⟨67, true, (142679/1000000)⟩, ⟨567, true, (140483/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 37, [82, 5, 61], ⟨15, true, (9709/31250)⟩⟩, ⟨.polynomial 58, [7, 80, 56], ⟨69, true, (328679/1000000)⟩⟩, ⟨.polynomial 59, [8, 82, 58], ⟨78, true, (328679/1000000)⟩⟩, ⟨.polynomial 40, [11, 78, 74], ⟨234, true, (78049/250000)⟩⟩, ⟨.polynomial 41, [4, 77, 69], ⟨239, true, (406083/1000000)⟩⟩, ⟨.polynomial 60, [14, 78, 60], ⟨269, true, (82121/250000)⟩⟩, ⟨.polynomial 62, [77, 73, 16], ⟨347, true, (326699/1000000)⟩⟩, ⟨.polynomial 42, [75, 74, 14], ⟨357, true, (326483/1000000)⟩⟩]
def state36 : List Endpoint := [⟨357, true, (326483/1000000)⟩, ⟨347, true, (326699/1000000)⟩, ⟨269, true, (82121/250000)⟩, ⟨239, true, (406083/1000000)⟩, ⟨234, true, (78049/250000)⟩, ⟨78, true, (328679/1000000)⟩, ⟨69, true, (328679/1000000)⟩, ⟨15, true, (9709/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 43, [76, 74, 12], ⟨359, true, (194597/500000)⟩⟩, ⟨.polynomial 63, [71, 19, 68], ⟨146, true, (326699/1000000)⟩⟩, ⟨.polynomial 47, [72, 11, 68], ⟨148, true, (194547/500000)⟩⟩, ⟨.polynomial 48, [72, 18, 70], ⟨156, true, (326483/1000000)⟩⟩, ⟨.polynomial 52, [95, 51, 50, 23, 94, 84, 58], ⟨47, true, (138053/1000000)⟩⟩, ⟨.polynomial 53, [89, 54, 50, 25, 88, 82, 60], ⟨256, true, (68439/500000)⟩⟩, ⟨.polynomial 64, [99, 79, 96, 9, 54, 5, 68], ⟨257, true, (118701/1000000)⟩⟩, ⟨.polynomial 55, [101, 58, 90, 93, 51, 28, 63], ⟨46, true, (118413/1000000)⟩⟩]
def state37 : List Endpoint := [⟨46, true, (118413/1000000)⟩, ⟨257, true, (118701/1000000)⟩, ⟨256, true, (68439/500000)⟩, ⟨47, true, (138053/1000000)⟩, ⟨156, true, (326483/1000000)⟩, ⟨148, true, (194547/500000)⟩, ⟨146, true, (326699/1000000)⟩, ⟨359, true, (194597/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨46, true, (118413/1000000)⟩, ⟨257, true, (118701/1000000)⟩, ⟨256, true, (68439/500000)⟩, ⟨47, true, (138053/1000000)⟩, ⟨156, true, (326483/1000000)⟩, ⟨148, true, (194547/500000)⟩, ⟨146, true, (326699/1000000)⟩, ⟨359, true, (194597/500000)⟩, ⟨357, true, (326483/1000000)⟩, ⟨347, true, (326699/1000000)⟩, ⟨269, true, (82121/250000)⟩, ⟨239, true, (406083/1000000)⟩, ⟨234, true, (78049/250000)⟩, ⟨78, true, (328679/1000000)⟩, ⟨69, true, (328679/1000000)⟩, ⟨15, true, (9709/31250)⟩, ⟨468, true, (62183/500000)⟩, ⟨579, true, (124371/1000000)⟩, ⟨17, true, (7793/62500)⟩, ⟨26, true, (1071/10000)⟩, ⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨169, false, (23151871415331/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (50778604921/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (231896213/1260020000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 52, 53, 54, 55, 56, 57, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 101, 103] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [12], ⟨123, true, (78049/250000)⟩⟩, ⟨.polynomial 35, [16], ⟨13, true, (9709/31250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [35, 43, 20, 62, 2, 22, 8], ⟨467, true, (140713/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [35, 20, 61, 63, 22, 5, 13], ⟨267, true, (142491/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [35, 29, 18, 63, 67, 61, 15], ⟨236, true, (126219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [35, 56, 60, 0, 6, 13, 26], ⟨567, true, (17563/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 22, 60, 61, 29, 9, 19], ⟨67, true, (35671/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [35, 13, 31, 58, 14, 50, 47], ⟨569, true, (203401/1000000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (203401/1000000)⟩, ⟨67, true, (35671/250000)⟩, ⟨567, true, (17563/125000)⟩, ⟨236, true, (126219/1000000)⟩, ⟨267, true, (142491/1000000)⟩, ⟨467, true, (140713/1000000)⟩, ⟨13, true, (9709/31250)⟩, ⟨123, true, (78049/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [36, 50, 30, 17, 15, 51, 48], ⟨579, true, (124427/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [36, 13, 33, 57, 59, 53, 14], ⟨468, true, (1944/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 51, 32, 18, 60, 54, 15], ⟨478, true, (203291/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [37, 46, 48, 50, 10, 6, 22], ⟨237, true, (55039/250000)⟩⟩, ⟨.polynomial 58, [5, 70, 47], ⟨69, true, (82171/250000)⟩⟩, ⟨.polynomial 59, [6, 72, 49], ⟨78, true, (82171/250000)⟩⟩, ⟨.polynomial 40, [9, 69, 65], ⟨234, true, (312219/1000000)⟩⟩, ⟨.polynomial 41, [3, 68, 60], ⟨239, true, (101539/250000)⟩⟩]
def state39 : List Endpoint := [⟨239, true, (101539/250000)⟩, ⟨234, true, (312219/1000000)⟩, ⟨78, true, (82171/250000)⟩, ⟨69, true, (82171/250000)⟩, ⟨237, true, (55039/250000)⟩, ⟨478, true, (203291/1000000)⟩, ⟨468, true, (1944/15625)⟩, ⟨579, true, (124427/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 60, [12, 69, 51], ⟨269, true, (328491/1000000)⟩⟩, ⟨.polynomial 62, [68, 64, 14], ⟨347, true, (326713/1000000)⟩⟩, ⟨.polynomial 42, [66, 65, 12], ⟨357, true, (40813/125000)⟩⟩, ⟨.polynomial 43, [67, 65, 11], ⟨359, true, (389401/1000000)⟩⟩, ⟨.polynomial 47, [62, 9, 58], ⟨148, true, (389291/1000000)⟩⟩, ⟨.polynomial 52, [82, 43, 42, 19, 81, 73, 48], ⟨47, true, (138059/1000000)⟩⟩, ⟨.polynomial 53, [78, 46, 42, 21, 77, 71, 50], ⟨256, true, (136887/1000000)⟩⟩, ⟨.polynomial 64, [85, 68, 83, 7, 46, 3, 57], ⟨257, true, (118737/1000000)⟩⟩]
def state40 : List Endpoint := [⟨257, true, (118737/1000000)⟩, ⟨256, true, (136887/1000000)⟩, ⟨47, true, (138059/1000000)⟩, ⟨148, true, (389291/1000000)⟩, ⟨359, true, (389401/1000000)⟩, ⟨357, true, (40813/125000)⟩, ⟨347, true, (326713/1000000)⟩, ⟨269, true, (328491/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨257, true, (118737/1000000)⟩, ⟨256, true, (136887/1000000)⟩, ⟨47, true, (138059/1000000)⟩, ⟨148, true, (389291/1000000)⟩, ⟨359, true, (389401/1000000)⟩, ⟨357, true, (40813/125000)⟩, ⟨347, true, (326713/1000000)⟩, ⟨269, true, (328491/1000000)⟩, ⟨239, true, (101539/250000)⟩, ⟨234, true, (312219/1000000)⟩, ⟨78, true, (82171/250000)⟩, ⟨69, true, (82171/250000)⟩, ⟨468, true, (1944/15625)⟩, ⟨579, true, (124427/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨456, true, (108597/1000000)⟩, ⟨457, true, (27073/250000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941541233/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 59, 60, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 87] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 34, [9], ⟨123, true, (312219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [27, 14, 47, 49, 15, 2, 8], ⟨267, true, (142493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [27, 22, 13, 49, 51, 47, 10], ⟨236, true, (126227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [27, 43, 46, 0, 3, 8, 19], ⟨567, true, (4391/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [27, 16, 46, 47, 22, 6, 14], ⟨67, true, (71343/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [27, 37, 22, 11, 9, 38, 35], ⟨579, true, (124449/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [27, 37, 23, 11, 45, 40, 9], ⟨478, true, (203371/1000000)⟩⟩, ⟨.polynomial 59, [2, 54, 35], ⟨78, true, (164343/500000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (164343/500000)⟩, ⟨478, true, (203371/1000000)⟩, ⟨579, true, (124449/1000000)⟩, ⟨67, true, (71343/500000)⟩, ⟨567, true, (4391/31250)⟩, ⟨236, true, (126227/1000000)⟩, ⟨267, true, (142493/1000000)⟩, ⟨123, true, (312219/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [6, 49, 35], ⟨269, true, (328493/1000000)⟩⟩, ⟨.polynomial 42, [46, 45, 5], ⟨357, true, (20407/62500)⟩⟩, ⟨.polynomial 47, [42, 3, 39], ⟨148, true, (389371/1000000)⟩⟩, ⟨.polynomial 53, [55, 30, 26, 10, 54, 49, 33], ⟨256, true, (13689/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [38, 6, 58, 60, 26, 0, 3], ⟨267, true, (71247/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [34, 44, 30, 3, 52, 47, 2], ⟨478, true, (50851/250000)⟩⟩, ⟨.polynomial 60, [1, 55, 41], ⟨269, true, (164247/500000)⟩⟩, ⟨.polynomial 47, [47, 1, 44], ⟨148, true, (97351/250000)⟩⟩]
def state42 : List Endpoint := [⟨148, true, (97351/250000)⟩, ⟨269, true, (164247/500000)⟩, ⟨478, true, (50851/250000)⟩, ⟨267, true, (71247/500000)⟩, ⟨256, true, (13689/100000)⟩, ⟨148, true, (389371/1000000)⟩, ⟨357, true, (20407/62500)⟩, ⟨269, true, (328493/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-97351/250000),[])]
def factor1 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-164343/500000),[])]
def factor2 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-164247/500000),[])]
def factor3 : Polynomial := [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9]), ((-93/1000),[])]
namespace CoordinateRelation4
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation4
def factor4 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨148, true, (97351/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((97351/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (164343/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((164343/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (164247/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((164247/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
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

def terminalBox : Box := [((31/251),(7727/20000)), ((31/251),(470307/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((451999/1000000),(156699/200000)), ((43301/200000),(3399/6250)), ((43301/200000),(65673/125000)), ((452191/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(487091/1000000)), ((31/251),(76729191/251000000)), ((163501/200000),1)]

def cutGroup0 : List Cut := [⟨0,11,false,(487091/1000000)⟩, ⟨1,9,true,(452191/1000000)⟩, ⟨2,6,true,(451999/1000000)⟩, ⟨3,8,false,(65673/125000)⟩, ⟨4,7,false,(3399/6250)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  exact coordinate_bounds p hbox hs hstate42


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨12,(76729191/251000000),true⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmmpmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmppl
