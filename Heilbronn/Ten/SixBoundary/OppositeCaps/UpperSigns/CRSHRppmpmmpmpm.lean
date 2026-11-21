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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpmp

/-! The scalar contradiction of the CR/SH route Rppmpmmpmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpm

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

namespace Stage0

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,3) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (6,2,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,7,9) true :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((2896941317501/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4271966723279/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10669999854891/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((10739079291/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-57602677/3150050000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-4150482723279/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((1285499073441/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((1076423183/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2104645016409/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((357/20000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-145493316581/5020000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((458472694969/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-227377104997/5020000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb19 := (Bracket.fact (6,9,3) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,2,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨2, .hull 4, .central false, .hull 3, false, true⟩]) ht13 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (3,9,7) true) :: tb19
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

def seeds : List Endpoint := [⟨149, false, (92793/200000)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (6579854846901/10040000000000)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (166001407571509/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3579163950729/12550000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (1127037373/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨34, true, (3460145153099/10040000000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (106752735207/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((106752735207/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (34629896895003/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((34629896895003/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (13136452543/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((13136452543/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (166001407571509/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 2 5 true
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
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (3579163950729/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-3579163950729/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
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
    floor_seed hs (0,5,8) false (1127037373/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1127037373/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3460145153099/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3460145153099/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,5,6⟩
def clause : Clause := [[(-1,[234, 356]), (-1,[235, 346]), (1,[236, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(1,[345, 136]), (-1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,3,4,5,1⟩
def clause : Clause := [[(-1,[346, 156]), (-1,[356, 146]), (1,[136, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(1,[239, 789]), (-1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 7 2 3 8 9
def clause : Clause := [[(-1,[238, 79]), (-1,[389, 27]), (1,[289, 37]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 8 3 4 5 9
def clause : Clause := [[(-1,[345, 289]), (-1,[459, 238]), (-1,[359, 248]), (1,[349, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 3 7 8
def clause : Clause := [[(1,[37, 289]), (-1,[378, 29]), (-1,[78, 239]), (-1,[38, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(1,[16, 358]), (-1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 6 7 8
def clause : Clause := [[(1,[267, 358]), (-1,[678, 235]), (-1,[278, 356]), (-1,[268, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(1,[467, 358]), (-1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(1,[58, 369]), (-1,[589, 36]), (-1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 3 5 6
def clause : Clause := [[(-1,[35, 146]), (-1,[356, 14]), (1,[56, 134]), (-1,[36, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (1,[567, 14]), (-1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (1,[134, 256]), (-1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 7 3 4 5 6
def clause : Clause := [[(-1,[345, 167]), (1,[456, 137]), (-1,[356, 147]), (-1,[346, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 3 4 5 6
def clause : Clause := [[(-1,[345, 168]), (1,[456, 138]), (-1,[356, 148]), (-1,[346, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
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
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (7,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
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
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (1,[45, 357]), (-1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 5 4 1 7 8
def clause : Clause := [[(-1,[147, 358]), (-1,[178, 345]), (1,[478, 135]), (-1,[148, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 1 8 0 2 4 6
def clause : Clause := [[(-1,[24, 168]), (-1,[246, 18]), (1,[46, 128]), (-1,[26, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (-1,[145, 379]), (1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(1,[135, 789]), (-1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (-1,[167, 345]), (1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 0 4 5 7
def clause : Clause := [[(-1,[45, 678]), (-1,[457, 68]), (-1,[57, 468]), (1,[47, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,3,5,1,6⟩
def clause : Clause := [[(-1,[345, 146]), (1,[134, 456]), (-1,[346, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,4,5,6,7⟩
def clause : Clause := [[(-1,[145, 167]), (1,[146, 157]), (-1,[147, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (-1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 6 4 5 7 9
def clause : Clause := [[(1,[457, 369]), (-1,[579, 346]), (-1,[479, 356]), (-1,[459, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(-1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 8 3 5 7 9
def clause : Clause := [[(1,[357, 689]), (-1,[579, 368]), (-1,[379, 568]), (-1,[359, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 7 9 0 2 1 6
def clause : Clause := [[(-1,[12, 679]), (1,[126, 79]), (-1,[16, 279]), (-1,[26, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.supportPent (4,5,9,7,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(-1,[27, 789]), (-1,[78, 279]), (1,[79, 278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,3,4,5,9⟩
def clause : Clause := [[(-1,[347, 579]), (1,[357, 479]), (-1,[379, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 7 4 5 8 9
def clause : Clause := [[(-1,[458, 79]), (1,[589, 47]), (-1,[489, 57]), (-1,[459, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 1 7 0 4 5 9
def clause : Clause := [[(-1,[45, 179]), (-1,[459, 17]), (-1,[59, 147]), (1,[49, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (-1,[57]), (1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(1,[357]), (-1,[379]), (-1,[359]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 5 0 1 6 7
def clause : Clause := [[(-1,[16, 357]), (-1,[167, 35]), (1,[67, 135]), (-1,[17, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 7 0 4 5 9
def clause : Clause := [[(-1,[45, 679]), (-1,[459, 67]), (-1,[59, 467]), (1,[49, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 6 3 5 7 9
def clause : Clause := [[(1,[357, 469]), (-1,[579, 346]), (-1,[379, 456]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (1,[567, 49]), (-1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by simpa [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C62.terms (by simpa [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.1
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have h := p.upper_area.2
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,7,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 54, 51], ⟨456, false, (55593/200000)⟩⟩, ⟨.polynomial 1, [4, 50, 33], ⟨136, false, (63/125)⟩⟩, ⟨.polynomial 2, [91, 79, 88, 82, 27], ⟨13, true, (114609/1000000)⟩⟩, ⟨.polynomial 3, [92, 59, 83, 69, 27], ⟨235, true, (42477/200000)⟩⟩, ⟨.polynomial 4, [93, 59, 1, 70, 28], ⟨123, true, (116803/1000000)⟩⟩, ⟨.polynomial 5, [86, 56, 85, 59, 13], ⟨36, true, (176527/1000000)⟩⟩, ⟨.polynomial 6, [72, 57, 2, 60, 14], ⟨236, true, (1539/15625)⟩⟩, ⟨.polynomial 7, [62, 58, 61, 59, 15], ⟨136, true, (49311/200000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (49311/200000)⟩, ⟨236, true, (1539/15625)⟩, ⟨36, true, (176527/1000000)⟩, ⟨123, true, (116803/1000000)⟩, ⟨235, true, (42477/200000)⟩, ⟨13, true, (114609/1000000)⟩, ⟨136, false, (63/125)⟩, ⟨456, false, (55593/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 53, 71, 64, 15], ⟨245, true, (10497/50000)⟩⟩, ⟨.polynomial 9, [89, 52, 83, 65, 31], ⟨359, true, (194841/1000000)⟩⟩, ⟨.polynomial 10, [90, 47, 86, 62, 29], ⟨357, true, (75533/500000)⟩⟩, ⟨.polynomial 11, [61, 54, 1, 55, 19], ⟨589, true, (94979/1000000)⟩⟩, ⟨.polynomial 12, [66, 50, 63, 54, 10], ⟨456, true, (25741/250000)⟩⟩, ⟨.polynomial 13, [96, 59, 80, 78, 22], ⟨38, true, (4231/40000)⟩⟩, ⟨.polynomial 14, [84, 42, 81, 46, 30], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 15, [76, 3, 72, 59, 26], ⟨489, true, (2757/25000)⟩⟩]
def state1 : List Endpoint := [⟨489, true, (2757/25000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨38, true, (4231/40000)⟩, ⟨456, true, (25741/250000)⟩, ⟨589, true, (94979/1000000)⟩, ⟨357, true, (75533/500000)⟩, ⟨359, true, (194841/1000000)⟩, ⟨245, true, (10497/50000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [90, 0, 83, 59, 36], ⟨589, true, (115451/1000000)⟩⟩, ⟨.polynomial 17, [75, 63, 74, 64, 30], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 18, [65, 105, 76, 98, 82, 94, 35], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 19, [60, 94, 49, 98, 59, 95, 38], ⟨478, true, (57101/500000)⟩⟩, ⟨.polynomial 20, [85, 88, 66, 104, 84, 89, 29], ⟨37, true, (3207/25000)⟩⟩, ⟨.polynomial 21, [77, 94, 66, 0, 76, 97, 26], ⟨47, true, (24263/200000)⟩⟩, ⟨.polynomial 22, [78, 79, 65, 87, 12, 83, 33], ⟨349, true, (77717/250000)⟩⟩, ⟨.polynomial 23, [71, 105, 92, 87, 9, 81, 32], ⟨37, true, (132171/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (132171/1000000)⟩, ⟨349, true, (77717/250000)⟩, ⟨47, true, (24263/200000)⟩, ⟨37, true, (3207/25000)⟩, ⟨478, true, (57101/500000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (115451/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [56, 104, 94, 76, 96, 75, 28], ⟨16, true, (8463/31250)⟩⟩, ⟨.polynomial 25, [52, 105, 94, 76, 95, 14, 29], ⟨67, true, (193651/1000000)⟩⟩, ⟨.polynomial 26, [53, 22, 85, 77, 86, 15, 30], ⟨267, true, (16097/125000)⟩⟩, ⟨.polynomial 27, [54, 83, 7, 78, 66, 16, 31], ⟨467, true, (13637/125000)⟩⟩, ⟨.polynomial 28, [11, 22, 95, 79, 102, 77, 46], ⟨369, true, (126491/1000000)⟩⟩, ⟨.polynomial 29, [70, 75, 59, 6, 69, 76, 31], ⟨478, true, (23427/200000)⟩⟩, ⟨.polynomial 30, [110, 72, 81, 108, 24, 75, 37], ⟨56, true, (14069/62500)⟩⟩, ⟨.polynomial 31, [111, 72, 107, 86, 7, 76, 52], ⟨357, true, (173597/1000000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (173597/1000000)⟩, ⟨56, true, (14069/62500)⟩, ⟨478, true, (23427/200000)⟩, ⟨369, true, (126491/1000000)⟩, ⟨467, true, (13637/125000)⟩, ⟨267, true, (16097/125000)⟩, ⟨67, true, (193651/1000000)⟩, ⟨16, true, (8463/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨357, true, (173597/1000000)⟩, ⟨56, true, (14069/62500)⟩, ⟨478, true, (23427/200000)⟩, ⟨369, true, (126491/1000000)⟩, ⟨467, true, (13637/125000)⟩, ⟨267, true, (16097/125000)⟩, ⟨67, true, (193651/1000000)⟩, ⟨16, true, (8463/31250)⟩, ⟨47, true, (24263/200000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (115451/1000000)⟩, ⟨489, true, (2757/25000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨456, true, (25741/250000)⟩, ⟨245, true, (10497/50000)⟩, ⟨136, true, (49311/200000)⟩, ⟨236, true, (1539/15625)⟩, ⟨36, true, (176527/1000000)⟩, ⟨123, true, (116803/1000000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (3579163950729/12550000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (279/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 10, 13, 14, 15, 16, 17, 19, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 97, 98, 99, 100, 102, 103, 105, 106, 108, 109, 112, 116, 117, 118, 119, 120, 121] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [1, 55, 6, 59, 81, 56, 39], ⟨567, true, (94023/1000000)⟩⟩, ⟨.polynomial 33, [75, 53, 73, 63, 20, 15, 28], ⟨256, true, (79703/500000)⟩⟩, ⟨.polynomial 34, [69, 49, 64, 57, 67, 53, 22], ⟨137, true, (155577/1000000)⟩⟩, ⟨.polynomial 35, [70, 49, 65, 57, 68, 53, 27], ⟨456, true, (113647/1000000)⟩⟩, ⟨.polynomial 36, [71, 50, 63, 65, 67, 57, 31], ⟨568, true, (99583/1000000)⟩⟩, ⟨.polynomial 37, [93, 18, 76, 80, 90, 17, 34], ⟨46, true, (13657/125000)⟩⟩, ⟨.polynomial 38, [93, 16, 87, 74, 90, 17, 40], ⟨257, true, (21961/200000)⟩⟩, ⟨.polynomial 39, [25, 1, 72], ⟨34, true, (378783/1000000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (378783/1000000)⟩, ⟨257, true, (21961/200000)⟩, ⟨46, true, (13657/125000)⟩, ⟨568, true, (99583/1000000)⟩, ⟨456, true, (113647/1000000)⟩, ⟨137, true, (155577/1000000)⟩, ⟨256, true, (79703/500000)⟩, ⟨567, true, (94023/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [2, 85, 61], ⟨48, true, (36907/125000)⟩⟩, ⟨.polynomial 41, [10, 86, 4], ⟨58, true, (417687/1000000)⟩⟩, ⟨.polynomial 42, [17, 87, 56], ⟨18, true, (28551/62500)⟩⟩, ⟨.polynomial 43, [17, 88, 53], ⟨78, true, (379651/1000000)⟩⟩, ⟨.polynomial 44, [18, 88, 53], ⟨69, true, (379651/1000000)⟩⟩, ⟨.polynomial 45, [30, 84, 78], ⟨234, true, (17781/62500)⟩⟩, ⟨.polynomial 46, [23, 83, 74], ⟨239, true, (32543/100000)⟩⟩, ⟨.polynomial 47, [8, 84, 63], ⟨259, true, (59161/200000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (59161/200000)⟩, ⟨239, true, (32543/100000)⟩, ⟨234, true, (17781/62500)⟩, ⟨69, true, (379651/1000000)⟩, ⟨78, true, (379651/1000000)⟩, ⟨18, true, (28551/62500)⟩, ⟨58, true, (417687/1000000)⟩, ⟨48, true, (36907/125000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [21, 86, 58], ⟨278, true, (39347/125000)⟩⟩, ⟨.polynomial 49, [22, 86, 58], ⟨269, true, (39347/125000)⟩⟩, ⟨.polynomial 50, [83, 80, 14], ⟨345, true, (299647/1000000)⟩⟩, ⟨.polynomial 51, [46, 84, 35], ⟨146, false, (26847/50000)⟩⟩, ⟨.polynomial 52, [82, 81, 15], ⟨358, true, (285583/1000000)⟩⟩, ⟨.polynomial 53, [37, 82, 67], ⟨138, true, (86511/200000)⟩⟩, ⟨.polynomial 54, [83, 25, 35], ⟨389, true, (21229/62500)⟩⟩, ⟨.polynomial 55, [78, 27, 70], ⟨146, true, (36887/125000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (36887/125000)⟩, ⟨389, true, (21229/62500)⟩, ⟨138, true, (86511/200000)⟩, ⟨358, true, (285583/1000000)⟩, ⟨146, false, (26847/50000)⟩, ⟨345, true, (299647/1000000)⟩, ⟨269, true, (39347/125000)⟩, ⟨278, true, (39347/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [79, 26, 68], ⟨148, true, (60627/200000)⟩⟩, ⟨.polynomial 57, [76, 24, 72], ⟨156, true, (280023/1000000)⟩⟩, ⟨.polynomial 58, [70, 69, 36], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 59, [15, 49], ⟨37, true, (181563/1000000)⟩⟩, ⟨.polynomial 60, [73, 8], ⟨149, true, (132561/1000000)⟩⟩, ⟨.polynomial 61, [15], ⟨123, true, (17781/62500)⟩⟩, ⟨.polynomial 62, [112], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 63, [97], ⟨145, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (17781/62500)⟩, ⟨149, true, (132561/1000000)⟩, ⟨37, true, (181563/1000000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (280023/1000000)⟩, ⟨148, true, (60627/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [13], ⟨135, false, (700353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [73, 93, 109, 5, 23, 12, 44], ⟨578, true, (168157/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [73, 89, 113, 42, 114, 91, 83], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [72, 86, 114, 116, 27, 16, 101], ⟨347, true, (183183/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [73, 87, 115, 117, 54, 98, 52], ⟨367, true, (126407/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [74, 88, 116, 118, 31, 33, 13], ⟨467, true, (136061/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [75, 89, 117, 119, 29, 96, 13], ⟨478, true, (15111/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [75, 4, 115, 120, 124, 37, 21], ⟨267, true, (16701/125000)⟩⟩]
def state8 : List Endpoint := [⟨267, true, (16701/125000)⟩, ⟨478, true, (15111/100000)⟩, ⟨467, true, (136061/1000000)⟩, ⟨367, true, (126407/1000000)⟩, ⟨347, true, (183183/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨578, true, (168157/1000000)⟩, ⟨135, false, (700353/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨267, true, (16701/125000)⟩, ⟨478, true, (15111/100000)⟩, ⟨467, true, (136061/1000000)⟩, ⟨367, true, (126407/1000000)⟩, ⟨347, true, (183183/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨578, true, (168157/1000000)⟩, ⟨135, false, (700353/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (17781/62500)⟩, ⟨149, true, (132561/1000000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨156, true, (280023/1000000)⟩, ⟨389, true, (21229/62500)⟩, ⟨138, true, (86511/200000)⟩, ⟨358, true, (285583/1000000)⟩, ⟨345, true, (299647/1000000)⟩, ⟨278, true, (39347/125000)⟩, ⟨259, true, (59161/200000)⟩, ⟨239, true, (32543/100000)⟩, ⟨234, true, (17781/62500)⟩, ⟨69, true, (379651/1000000)⟩, ⟨78, true, (379651/1000000)⟩, ⟨18, true, (28551/62500)⟩, ⟨34, true, (378783/1000000)⟩, ⟨46, true, (13657/125000)⟩, ⟨568, true, (99583/1000000)⟩, ⟨137, true, (155577/1000000)⟩, ⟨357, true, (173597/1000000)⟩, ⟨16, true, (8463/31250)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (115451/1000000)⟩, ⟨245, true, (10497/50000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 32, 34, 35, 37, 40, 47, 50, 51, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 86, 87, 89, 91, 93, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 121, 122, 123, 126, 127, 128, 129] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,1, false⟩, [50, 58, 82, 30, 87, 45], ⟨126, false, (616539/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [51, 59, 83, 31, 81, 13], ⟨689, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 0, 24, 84, 92, 81, 22], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 34, 84, 26, 93, 82, 23], ⟨237, true, (48419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 2,8, true⟩, [51, 71, 79, 0, 83, 48], ⟨278, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [52, 72, 80, 1, 38, 22, 69], ⟨457, true, (26593/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [53, 73, 81, 2, 80, 20], ⟨789, true, (25533/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 62, 83, 7, 40, 1, 72], ⟨456, true, (115501/1000000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (115501/1000000)⟩, ⟨789, true, (25533/200000)⟩, ⟨457, true, (26593/200000)⟩, ⟨278, false, (1297/2000)⟩, ⟨237, true, (48419/250000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨126, false, (616539/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 5,9, false⟩, [3, 63, 84, 8, 27, 13, 40], ⟨569, true, (141389/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [53, 2, 84, 27, 96, 33, 92], ⟨17, true, (65801/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [53, 2, 79, 82, 100, 99, 98], ⟨26, true, (62827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [54, 3, 80, 83, 36, 97], ⟨36, true, (183371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [55, 4, 81, 84, 54, 78], ⟨146, false, (500359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,9, true⟩, [56, 5, 82, 85, 54, 77], ⟨469, false, (475949/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [57, 6, 83, 86, 21, 22], ⟨156, false, (120231/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,1, true⟩, [55, 42, 83, 84, 24, 100, 39], ⟨16, true, (157321/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (157321/500000)⟩, ⟨156, false, (120231/250000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨146, false, (500359/1000000)⟩, ⟨36, true, (183371/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨17, true, (65801/500000)⟩, ⟨569, true, (141389/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 2,9, true⟩, [56, 43, 84, 85, 36, 35, 90], ⟨269, true, (19099/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [55, 73, 84, 45, 86, 30, 8], ⟨567, true, (64563/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [55, 73, 86, 21, 35, 12, 83], ⟨456, true, (4249/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [6, 78, 21, 82, 40, 29, 16], ⟨237, true, (48509/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 79, 22, 83, 37, 27, 89], ⟨357, false, (367029/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 80, 23, 84, 94, 55], ⟨137, true, (174817/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [7, 81, 4, 83, 110, 109, 11], ⟨27, true, (57533/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [8, 82, 5, 84, 109, 32, 11], ⟨37, true, (69311/250000)⟩⟩]
def state11 : List Endpoint := [⟨37, true, (69311/250000)⟩, ⟨27, true, (57533/500000)⟩, ⟨137, true, (174817/1000000)⟩, ⟨357, false, (367029/1000000)⟩, ⟨237, true, (48509/250000)⟩, ⟨456, true, (4249/31250)⟩, ⟨567, true, (64563/500000)⟩, ⟨269, true, (19099/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨37, true, (69311/250000)⟩, ⟨27, true, (57533/500000)⟩, ⟨137, true, (174817/1000000)⟩, ⟨357, false, (367029/1000000)⟩, ⟨237, true, (48509/250000)⟩, ⟨456, true, (4249/31250)⟩, ⟨567, true, (64563/500000)⟩, ⟨269, true, (19099/50000)⟩, ⟨16, true, (157321/500000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨36, true, (183371/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨17, true, (65801/500000)⟩, ⟨457, true, (26593/200000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨478, true, (15111/100000)⟩, ⟨467, true, (136061/1000000)⟩, ⟨347, true, (183183/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨578, true, (168157/1000000)⟩, ⟨135, false, (700353/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (132561/1000000)⟩, ⟨138, true, (86511/200000)⟩, ⟨358, true, (285583/1000000)⟩, ⟨78, true, (379651/1000000)⟩, ⟨46, true, (13657/125000)⟩, ⟨357, true, (173597/1000000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 18, 21, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 39, 40, 47, 50, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 108, 110, 111, 112, 113, 114] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [10, 28, 67], ⟨34, true, (385627/1000000)⟩⟩, ⟨.polynomial 66, [78, 13, 57], ⟨15, true, (158801/500000)⟩⟩, ⟨.polynomial 67, [79, 77, 21], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 68, [11, 79, 56], ⟨18, true, (250321/500000)⟩⟩, ⟨.polynomial 69, [18, 76, 71], ⟨234, true, (303661/1000000)⟩⟩, ⟨.polynomial 70, [9, 75, 67], ⟨239, true, (95009/250000)⟩⟩, ⟨.polynomial 0, [73, 70, 11], ⟨345, true, (20123/62500)⟩⟩, ⟨.polynomial 71, [65, 24, 61], ⟨146, true, (322061/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (322061/1000000)⟩, ⟨345, true, (20123/62500)⟩, ⟨239, true, (95009/250000)⟩, ⟨234, true, (303661/1000000)⟩, ⟨18, true, (250321/500000)⟩, ⟨59, true, (75493/250000)⟩, ⟨15, true, (158801/500000)⟩, ⟨34, true, (385627/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [66, 24, 60], ⟨148, true, (33711/100000)⟩⟩, ⟨.polynomial 73, [65, 15, 63], ⟨156, true, (157563/500000)⟩⟩, ⟨.polynomial 74, [66, 30, 62], ⟨158, true, (354157/1000000)⟩⟩, ⟨.polynomial 5, [10, 75, 89, 78, 50], ⟨36, true, (184743/1000000)⟩⟩, ⟨.polynomial 8, [7, 73, 85, 5, 50], ⟨245, true, (239693/1000000)⟩⟩, ⟨.polynomial 75, [6, 37, 81, 72, 50], ⟨145, true, (3247/25000)⟩⟩, ⟨.polynomial 76, [92, 27, 91, 7, 17], ⟨45, true, (275773/1000000)⟩⟩, ⟨.polynomial 77, [93, 5, 13, 79, 36], ⟨56, true, (56673/200000)⟩⟩]
def state13 : List Endpoint := [⟨56, true, (56673/200000)⟩, ⟨45, true, (275773/1000000)⟩, ⟨145, true, (3247/25000)⟩, ⟨245, true, (239693/1000000)⟩, ⟨36, true, (184743/1000000)⟩, ⟨158, true, (354157/1000000)⟩, ⟨156, true, (157563/500000)⟩, ⟨148, true, (33711/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [76, 71, 75, 5, 38], ⟨589, true, (1359/10000)⟩⟩, ⟨.polynomial 79, [7, 83, 70, 10, 6, 84, 55], ⟨568, true, (13147/125000)⟩⟩, ⟨.polynomial 24, [71, 96, 94, 83, 14, 82, 54], ⟨16, true, (78811/250000)⟩⟩, ⟨.polynomial 25, [69, 97, 46, 83, 95, 48, 55], ⟨67, true, (109171/500000)⟩⟩, ⟨.polynomial 80, [78, 46, 72, 13, 11, 49, 41], ⟨478, true, (41059/250000)⟩⟩, ⟨.polynomial 81, [6, 23, 34, 44, 98, 89, 42], ⟨47, true, (106981/500000)⟩⟩, ⟨.polynomial 82, [8, 84, 77, 40, 81, 24, 25], ⟨149, true, (170037/1000000)⟩⟩, ⟨.polynomial 83, [104, 76, 95, 19, 34, 14, 64], ⟨46, true, (126063/1000000)⟩⟩]
def state14 : List Endpoint := [⟨46, true, (126063/1000000)⟩, ⟨149, true, (170037/1000000)⟩, ⟨47, true, (106981/500000)⟩, ⟨478, true, (41059/250000)⟩, ⟨67, true, (109171/500000)⟩, ⟨16, true, (78811/250000)⟩, ⟨568, true, (13147/125000)⟩, ⟨589, true, (1359/10000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 35, [17, 77, 88, 15, 91, 13, 59], ⟨456, true, (68283/500000)⟩⟩, ⟨.polynomial 84, [18, 76, 11, 87, 93, 44, 46], ⟨479, true, (4373/25000)⟩⟩, ⟨.polynomial 85, [15, 88, 51, 45, 52, 77, 47], ⟨789, true, (78289/500000)⟩⟩, ⟨.polynomial 38, [107, 0, 104, 96, 28, 10, 72], ⟨257, true, (61321/500000)⟩⟩, ⟨.polynomial 39, [16, 4, 95], ⟨34, true, (201903/500000)⟩⟩, ⟨.polynomial 86, [7, 41, 87], ⟨14, true, (109641/250000)⟩⟩, ⟨.polynomial 41, [14, 106, 12], ⟨58, true, (481541/1000000)⟩⟩, ⟨.polynomial 42, [12, 107, 84], ⟨18, true, (125311/250000)⟩⟩]
def state15 : List Endpoint := [⟨18, true, (125311/250000)⟩, ⟨58, true, (481541/1000000)⟩, ⟨14, true, (109641/250000)⟩, ⟨34, true, (201903/500000)⟩, ⟨257, true, (61321/500000)⟩, ⟨789, true, (78289/500000)⟩, ⟨479, true, (4373/25000)⟩, ⟨456, true, (68283/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨18, true, (125311/250000)⟩, ⟨58, true, (481541/1000000)⟩, ⟨14, true, (109641/250000)⟩, ⟨34, true, (201903/500000)⟩, ⟨257, true, (61321/500000)⟩, ⟨789, true, (78289/500000)⟩, ⟨479, true, (4373/25000)⟩, ⟨456, true, (68283/500000)⟩, ⟨46, true, (126063/1000000)⟩, ⟨149, true, (170037/1000000)⟩, ⟨47, true, (106981/500000)⟩, ⟨478, true, (41059/250000)⟩, ⟨67, true, (109171/500000)⟩, ⟨568, true, (13147/125000)⟩, ⟨589, true, (1359/10000)⟩, ⟨145, true, (3247/25000)⟩, ⟨245, true, (239693/1000000)⟩, ⟨36, true, (184743/1000000)⟩, ⟨156, true, (157563/500000)⟩, ⟨146, true, (322061/1000000)⟩, ⟨239, true, (95009/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨15, true, (158801/500000)⟩, ⟨37, true, (69311/250000)⟩, ⟨137, true, (174817/1000000)⟩, ⟨269, true, (19099/50000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨17, true, (65801/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨347, true, (183183/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 20, 22, 24, 26, 29, 30, 32, 34, 39, 41, 43, 44, 47, 50, 51, 54, 57, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [12, 76, 53], ⟨78, true, (202171/500000)⟩⟩, ⟨.polynomial 47, [5, 72, 32], ⟨259, true, (165807/500000)⟩⟩, ⟨.polynomial 87, [73, 45, 7], ⟨278, false, (626917/1000000)⟩⟩, ⟨.polynomial 50, [71, 69, 10], ⟨345, true, (161283/500000)⟩⟩, ⟨.polynomial 52, [70, 69, 17], ⟨358, true, (36397/125000)⟩⟩, ⟨.polynomial 56, [66, 16, 60], ⟨148, true, (87559/250000)⟩⟩, ⟨.polynomial 88, [36, 48], ⟨357, true, (100103/500000)⟩⟩, ⟨.polynomial 62, [29], ⟨13, true, (158801/500000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (158801/500000)⟩, ⟨357, true, (100103/500000)⟩, ⟨148, true, (87559/250000)⟩, ⟨358, true, (36397/125000)⟩, ⟨345, true, (161283/500000)⟩, ⟨278, false, (626917/1000000)⟩, ⟨259, true, (165807/500000)⟩, ⟨78, true, (202171/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 63, [23], ⟨134, false, (21753/25000)⟩⟩, ⟨.polynomial 64, [5], ⟨135, false, (338717/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [62, 74, 85, 33, 11, 5, 24], ⟨578, true, (11987/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [62, 72, 39, 21, 32, 73, 69], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [62, 18, 87, 22, 39, 85, 37], ⟨267, true, (34963/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [62, 72, 41, 90, 16, 9, 82], ⟨347, true, (24147/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [63, 73, 42, 91, 31, 80, 48], ⟨367, true, (25513/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [64, 74, 43, 92, 23, 22, 34], ⟨467, true, (6231/40000)⟩⟩]
def state17 : List Endpoint := [⟨467, true, (6231/40000)⟩, ⟨367, true, (25513/200000)⟩, ⟨347, true, (24147/62500)⟩, ⟨267, true, (34963/200000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨578, true, (11987/62500)⟩, ⟨135, false, (338717/500000)⟩, ⟨134, false, (21753/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 21, 91, 15, 98, 90, 36], ⟨237, true, (112707/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 4,5, false⟩, [63, 81, 88, 0, 33, 13, 79], ⟨457, true, (13947/100000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,9, false⟩, [15, 71, 90, 5, 16, 6, 32], ⟨569, true, (155143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [61, 26, 85, 87, 22, 97], ⟨36, true, (188387/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [62, 27, 86, 88, 11, 35], ⟨146, false, (247631/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [63, 28, 87, 89, 11, 53], ⟨156, false, (467193/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [64, 29, 88, 90, 86, 28, 10], ⟨679, true, (114593/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,1, true⟩, [63, 36, 88, 89, 15, 45, 23], ⟨16, true, (88603/250000)⟩⟩]
def state18 : List Endpoint := [⟨16, true, (88603/250000)⟩, ⟨679, true, (114593/1000000)⟩, ⟨156, false, (467193/1000000)⟩, ⟨146, false, (247631/500000)⟩, ⟨36, true, (188387/1000000)⟩, ⟨569, true, (155143/1000000)⟩, ⟨457, true, (13947/100000)⟩, ⟨237, true, (112707/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [62, 78, 88, 48, 90, 42, 5], ⟨567, true, (138693/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,5, false⟩, [62, 78, 90, 10, 21, 7, 88], ⟨456, true, (70547/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [5, 83, 10, 87, 77, 34], ⟨47, false, (17861/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [6, 84, 11, 88, 29, 3], ⟨17, true, (18613/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 85, 12, 89, 24, 18, 94], ⟨357, false, (344983/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 86, 13, 90, 98, 63], ⟨137, true, (22077/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [8, 87, 5, 89, 108, 22, 10], ⟨37, true, (295949/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 88, 6, 90, 94, 25, 91], ⟨478, true, (42341/250000)⟩⟩]
def state19 : List Endpoint := [⟨478, true, (42341/250000)⟩, ⟨37, true, (295949/1000000)⟩, ⟨137, true, (22077/125000)⟩, ⟨357, false, (344983/1000000)⟩, ⟨17, true, (18613/125000)⟩, ⟨47, false, (17861/40000)⟩, ⟨456, true, (70547/500000)⟩, ⟨567, true, (138693/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨478, true, (42341/250000)⟩, ⟨37, true, (295949/1000000)⟩, ⟨137, true, (22077/125000)⟩, ⟨357, false, (344983/1000000)⟩, ⟨17, true, (18613/125000)⟩, ⟨47, false, (17861/40000)⟩, ⟨456, true, (70547/500000)⟩, ⟨567, true, (138693/1000000)⟩, ⟨16, true, (88603/250000)⟩, ⟨679, true, (114593/1000000)⟩, ⟨146, false, (247631/500000)⟩, ⟨36, true, (188387/1000000)⟩, ⟨457, true, (13947/100000)⟩, ⟨237, true, (112707/500000)⟩, ⟨467, true, (6231/40000)⟩, ⟨347, true, (24147/62500)⟩, ⟨579, true, (118809/1000000)⟩, ⟨578, true, (11987/62500)⟩, ⟨135, false, (338717/500000)⟩, ⟨13, true, (158801/500000)⟩, ⟨357, true, (100103/500000)⟩, ⟨358, true, (36397/125000)⟩, ⟨78, true, (202171/500000)⟩, ⟨46, true, (126063/1000000)⟩, ⟨149, true, (170037/1000000)⟩, ⟨47, true, (106981/500000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 27, 31, 40, 41, 42, 58, 59, 61, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 65, [11, 23, 63], ⟨34, true, (8149/20000)⟩⟩, ⟨.polynomial 89, [26, 5, 57], ⟨14, true, (227933/500000)⟩⟩, ⟨.polynomial 66, [73, 6, 56], ⟨15, true, (41863/125000)⟩⟩, ⟨.polynomial 67, [74, 72, 19], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 68, [12, 74, 55], ⟨18, true, (135103/250000)⟩⟩, ⟨.polynomial 70, [18, 71, 64], ⟨239, true, (205707/500000)⟩⟩, ⟨.polynomial 0, [69, 67, 12], ⟨345, true, (163547/500000)⟩⟩, ⟨.polynomial 71, [63, 21, 59], ⟨146, true, (13671/40000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (13671/40000)⟩, ⟨345, true, (163547/500000)⟩, ⟨239, true, (205707/500000)⟩, ⟨18, true, (135103/250000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨15, true, (41863/125000)⟩, ⟨14, true, (227933/500000)⟩, ⟨34, true, (8149/20000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 72, [64, 8, 58], ⟨148, true, (88841/250000)⟩⟩, ⟨.polynomial 73, [63, 16, 61], ⟨156, true, (324693/1000000)⟩⟩, ⟨.polynomial 74, [64, 27, 60], ⟨158, true, (5903/15625)⟩⟩, ⟨.polynomial 90, [63, 60, 20], ⟨169, true, (300593/1000000)⟩⟩, ⟨.polynomial 5, [11, 73, 84, 75, 50], ⟨36, true, (189117/1000000)⟩⟩, ⟨.polynomial 75, [6, 37, 77, 70, 50], ⟨145, true, (9097/62500)⟩⟩, ⟨.polynomial 76, [86, 26, 85, 7, 17], ⟨45, true, (152443/500000)⟩⟩, ⟨.polynomial 77, [87, 5, 12, 76, 33], ⟨56, true, (302897/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (302897/1000000)⟩, ⟨45, true, (152443/500000)⟩, ⟨145, true, (9097/62500)⟩, ⟨36, true, (189117/1000000)⟩, ⟨169, true, (300593/1000000)⟩, ⟨158, true, (5903/15625)⟩, ⟨156, true, (324693/1000000)⟩, ⟨148, true, (88841/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 91, [9, 69, 78, 73, 45], ⟨359, true, (262323/1000000)⟩⟩, ⟨.polynomial 78, [75, 70, 74, 6, 46], ⟨589, true, (143083/1000000)⟩⟩, ⟨.polynomial 92, [16, 70, 26, 74, 28], ⟨17, true, (152153/1000000)⟩⟩, ⟨.polynomial 25, [67, 91, 41, 80, 89, 39, 55], ⟨67, true, (1829/8000)⟩⟩, ⟨.polynomial 93, [12, 40, 72, 13, 76, 81, 38], ⟨467, true, (79339/500000)⟩⟩, ⟨.polynomial 80, [77, 42, 71, 14, 12, 41, 39], ⟨478, true, (1899/10000)⟩⟩, ⟨.polynomial 81, [7, 24, 34, 41, 93, 86, 40], ⟨47, true, (240149/1000000)⟩⟩, ⟨.polynomial 82, [9, 82, 76, 38, 80, 25, 26], ⟨149, true, (191001/1000000)⟩⟩]
def state22 : List Endpoint := [⟨149, true, (191001/1000000)⟩, ⟨47, true, (240149/1000000)⟩, ⟨478, true, (1899/10000)⟩, ⟨467, true, (79339/500000)⟩, ⟨67, true, (1829/8000)⟩, ⟨17, true, (152153/1000000)⟩, ⟨589, true, (143083/1000000)⟩, ⟨359, true, (262323/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 83, [99, 75, 91, 19, 51, 15, 64], ⟨46, true, (2082/15625)⟩⟩, ⟨.polynomial 35, [18, 76, 86, 16, 88, 14, 60], ⟨456, true, (142903/1000000)⟩⟩, ⟨.polynomial 94, [11, 74, 38, 96, 97, 81, 31], ⟨568, true, (111917/1000000)⟩⟩, ⟨.polynomial 84, [20, 76, 13, 86, 91, 43, 45], ⟨479, true, (933/5000)⟩⟩, ⟨.polynomial 85, [17, 87, 58, 44, 49, 77, 46], ⟨789, true, (167699/1000000)⟩⟩, ⟨.polynomial 39, [16, 4, 92], ⟨34, true, (83073/200000)⟩⟩, ⟨.polynomial 86, [7, 11, 86], ⟨14, true, (242651/500000)⟩⟩, ⟨.polynomial 95, [102, 12, 85], ⟨15, true, (338153/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (338153/1000000)⟩, ⟨14, true, (242651/500000)⟩, ⟨34, true, (83073/200000)⟩, ⟨789, true, (167699/1000000)⟩, ⟨479, true, (933/5000)⟩, ⟨568, true, (111917/1000000)⟩, ⟨456, true, (142903/1000000)⟩, ⟨46, true, (2082/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 41, [16, 102, 5], ⟨58, true, (253907/500000)⟩⟩, ⟨.polynomial 43, [13, 103, 81], ⟨78, true, (3317/8000)⟩⟩, ⟨.polynomial 50, [97, 95, 8], ⟨345, true, (328903/1000000)⟩⟩, ⟨.polynomial 50, [73, 96, 9], ⟨346, false, (114031/500000)⟩⟩, ⟨.polynomial 52, [97, 96, 9], ⟨358, true, (297917/1000000)⟩⟩, ⟨.polynomial 55, [93, 16, 89], ⟨146, true, (172339/500000)⟩⟩, ⟨.polynomial 56, [94, 16, 88], ⟨148, true, (3759/10000)⟩⟩, ⟨.polynomial 88, [54, 77], ⟨357, true, (26391/125000)⟩⟩]
def state24 : List Endpoint := [⟨357, true, (26391/125000)⟩, ⟨148, true, (3759/10000)⟩, ⟨146, true, (172339/500000)⟩, ⟨358, true, (297917/1000000)⟩, ⟨346, false, (114031/500000)⟩, ⟨345, true, (328903/1000000)⟩, ⟨78, true, (3317/8000)⟩, ⟨58, true, (253907/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨357, true, (26391/125000)⟩, ⟨148, true, (3759/10000)⟩, ⟨146, true, (172339/500000)⟩, ⟨358, true, (297917/1000000)⟩, ⟨346, false, (114031/500000)⟩, ⟨345, true, (328903/1000000)⟩, ⟨78, true, (3317/8000)⟩, ⟨58, true, (253907/500000)⟩, ⟨15, true, (338153/1000000)⟩, ⟨14, true, (242651/500000)⟩, ⟨34, true, (83073/200000)⟩, ⟨789, true, (167699/1000000)⟩, ⟨479, true, (933/5000)⟩, ⟨568, true, (111917/1000000)⟩, ⟨456, true, (142903/1000000)⟩, ⟨46, true, (2082/15625)⟩, ⟨149, true, (191001/1000000)⟩, ⟨47, true, (240149/1000000)⟩, ⟨17, true, (152153/1000000)⟩, ⟨589, true, (143083/1000000)⟩, ⟨359, true, (262323/1000000)⟩, ⟨45, true, (152443/500000)⟩, ⟨145, true, (9097/62500)⟩, ⟨36, true, (189117/1000000)⟩, ⟨169, true, (300593/1000000)⟩, ⟨156, true, (324693/1000000)⟩, ⟨239, true, (205707/500000)⟩, ⟨18, true, (135103/250000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨37, true, (295949/1000000)⟩, ⟨137, true, (22077/125000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 25, 26, 27, 28, 30, 34, 35, 36, 41, 42, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [8], ⟨13, true, (338153/1000000)⟩⟩, ⟨.polynomial 63, [23], ⟨134, false, (53403/62500)⟩⟩, ⟨.polynomial 64, [7], ⟨135, false, (671097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [54, 66, 76, 32, 24, 8, 64], ⟨457, true, (35741/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [55, 67, 77, 33, 11, 7, 23], ⟨578, true, (40211/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [55, 65, 23, 22, 33, 66, 62], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [54, 64, 24, 81, 16, 11, 74], ⟨347, true, (98133/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [55, 65, 25, 82, 30, 72, 43], ⟨367, true, (128181/1000000)⟩⟩]
def state25 : List Endpoint := [⟨367, true, (128181/1000000)⟩, ⟨347, true, (98133/250000)⟩, ⟨579, true, (2979/25000)⟩, ⟨578, true, (40211/200000)⟩, ⟨457, true, (35741/250000)⟩, ⟨135, false, (671097/1000000)⟩, ⟨134, false, (53403/62500)⟩, ⟨13, true, (338153/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 66, 26, 83, 23, 22, 10], ⟨467, true, (82633/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [56, 20, 82, 15, 89, 81, 35], ⟨237, true, (1949/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [52, 24, 75, 77, 20, 86], ⟨36, true, (11919/62500)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [53, 25, 76, 78, 9, 33], ⟨146, false, (120683/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [54, 26, 77, 79, 9, 46], ⟨156, false, (115849/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [55, 27, 78, 80, 76, 25, 7], ⟨679, true, (23401/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [12, 16, 50, 81, 19, 36], ⟨456, true, (148519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [13, 17, 51, 82, 35, 76, 72], ⟨569, true, (161303/1000000)⟩⟩]
def state26 : List Endpoint := [⟨569, true, (161303/1000000)⟩, ⟨456, true, (148519/1000000)⟩, ⟨679, true, (23401/200000)⟩, ⟨156, false, (115849/250000)⟩, ⟨146, false, (120683/250000)⟩, ⟨36, true, (11919/62500)⟩, ⟨237, true, (1949/8000)⟩, ⟨467, true, (82633/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,5), 6, 0,1, true⟩, [56, 29, 80, 81, 15, 24, 43], ⟨16, true, (75739/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [56, 70, 80, 47, 82, 42, 1], ⟨567, true, (70861/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [6, 74, 9, 78, 68, 33], ⟨47, false, (218593/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [7, 75, 10, 79, 28, 2], ⟨17, true, (41613/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [8, 76, 11, 80, 18, 24], ⟨347, false, (569161/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [9, 77, 12, 81, 26, 18, 86], ⟨357, false, (165619/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 78, 13, 82, 90, 58], ⟨137, true, (181201/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [11, 79, 14, 83, 39, 47], ⟨179, true, (94707/1000000)⟩⟩]
def state27 : List Endpoint := [⟨179, true, (94707/1000000)⟩, ⟨137, true, (181201/1000000)⟩, ⟨357, false, (165619/500000)⟩, ⟨347, false, (569161/1000000)⟩, ⟨17, true, (41613/250000)⟩, ⟨47, false, (218593/500000)⟩, ⟨567, true, (70861/500000)⟩, ⟨16, true, (75739/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [11, 80, 6, 82, 102, 101, 56], ⟨27, true, (1159/10000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 81, 7, 83, 101, 24, 14], ⟨37, true, (19069/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [13, 82, 8, 84, 60, 63], ⟨457, false, (119481/500000)⟩⟩, ⟨.polynomial 65, [16, 42, 94], ⟨34, true, (52119/125000)⟩⟩, ⟨.polynomial 89, [45, 8, 88], ⟨14, true, (499601/1000000)⟩⟩, ⟨.polynomial 66, [104, 9, 87], ⟨15, true, (88113/250000)⟩⟩, ⟨.polynomial 67, [105, 103, 24], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 68, [14, 105, 86], ⟨18, true, (112939/200000)⟩⟩]
def state28 : List Endpoint := [⟨18, true, (112939/200000)⟩, ⟨59, true, (7629/25000)⟩, ⟨15, true, (88113/250000)⟩, ⟨14, true, (499601/1000000)⟩, ⟨34, true, (52119/125000)⟩, ⟨457, false, (119481/500000)⟩, ⟨37, true, (19069/62500)⟩, ⟨27, true, (1159/10000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨18, true, (112939/200000)⟩, ⟨59, true, (7629/25000)⟩, ⟨15, true, (88113/250000)⟩, ⟨14, true, (499601/1000000)⟩, ⟨34, true, (52119/125000)⟩, ⟨457, false, (119481/500000)⟩, ⟨37, true, (19069/62500)⟩, ⟨27, true, (1159/10000)⟩, ⟨179, true, (94707/1000000)⟩, ⟨137, true, (181201/1000000)⟩, ⟨357, false, (165619/500000)⟩, ⟨347, false, (569161/1000000)⟩, ⟨47, false, (218593/500000)⟩, ⟨567, true, (70861/500000)⟩, ⟨16, true, (75739/200000)⟩, ⟨456, true, (148519/1000000)⟩, ⟨679, true, (23401/200000)⟩, ⟨146, false, (120683/250000)⟩, ⟨237, true, (1949/8000)⟩, ⟨467, true, (82633/500000)⟩, ⟨367, true, (128181/1000000)⟩, ⟨347, true, (98133/250000)⟩, ⟨579, true, (2979/25000)⟩, ⟨578, true, (40211/200000)⟩, ⟨457, true, (35741/250000)⟩, ⟨135, false, (671097/1000000)⟩, ⟨134, false, (53403/62500)⟩, ⟨13, true, (338153/1000000)⟩, ⟨357, true, (26391/125000)⟩, ⟨148, true, (3759/10000)⟩, ⟨358, true, (297917/1000000)⟩, ⟨78, true, (3317/8000)⟩, ⟨479, true, (933/5000)⟩, ⟨149, true, (191001/1000000)⟩, ⟨145, true, (9097/62500)⟩, ⟨469, false, (475949/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 38, 44, 48, 54, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 70, [18, 71, 64], ⟨239, true, (3437/8000)⟩⟩, ⟨.polynomial 0, [69, 67, 16], ⟨345, true, (334519/1000000)⟩⟩, ⟨.polynomial 96, [11, 66, 10], ⟨139, true, (92227/250000)⟩⟩, ⟨.polynomial 71, [64, 22, 60], ⟨146, true, (175633/500000)⟩⟩, ⟨.polynomial 73, [63, 17, 61], ⟨156, true, (163861/500000)⟩⟩, ⟨.polynomial 74, [64, 28, 60], ⟨158, true, (77411/200000)⟩⟩, ⟨.polynomial 90, [63, 14, 22], ⟨169, true, (38089/125000)⟩⟩, ⟨.polynomial 5, [11, 73, 83, 75, 52], ⟨36, true, (95511/500000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (95511/500000)⟩, ⟨169, true, (38089/125000)⟩, ⟨158, true, (77411/200000)⟩, ⟨156, true, (163861/500000)⟩, ⟨146, true, (175633/500000)⟩, ⟨139, true, (92227/250000)⟩, ⟨345, true, (334519/1000000)⟩, ⟨239, true, (3437/8000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 97, [6, 4, 76, 42, 34], ⟨456, true, (153363/1000000)⟩⟩, ⟨.polynomial 75, [7, 42, 78, 71, 53], ⟨145, true, (19447/125000)⟩⟩, ⟨.polynomial 76, [86, 34, 85, 8, 20], ⟨45, true, (81319/250000)⟩⟩, ⟨.polynomial 77, [87, 6, 13, 77, 36], ⟨56, true, (19413/62500)⟩⟩, ⟨.polynomial 91, [10, 70, 79, 74, 50], ⟨359, true, (13229/50000)⟩⟩, ⟨.polynomial 78, [76, 71, 75, 7, 51], ⟨589, true, (145899/1000000)⟩⟩, ⟨.polynomial 98, [66, 39, 41, 4, 83], ⟨15, false, (326167/500000)⟩⟩, ⟨.polynomial 92, [18, 72, 29, 76, 32], ⟨17, true, (84603/500000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (84603/500000)⟩, ⟨15, false, (326167/500000)⟩, ⟨589, true, (145899/1000000)⟩, ⟨359, true, (13229/50000)⟩, ⟨56, true, (19413/62500)⟩, ⟨45, true, (81319/250000)⟩, ⟨145, true, (19447/125000)⟩, ⟨456, true, (153363/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 99, [6, 73, 77, 11, 33], ⟨157, true, (93109/1000000)⟩⟩, ⟨.polynomial 100, [78, 10, 50, 74, 34], ⟨179, true, (191/2000)⟩⟩, ⟨.polynomial 25, [72, 94, 49, 84, 92, 46, 61], ⟨67, true, (1863/8000)⟩⟩, ⟨.polynomial 93, [15, 47, 76, 17, 80, 85, 44], ⟨467, true, (169753/1000000)⟩⟩, ⟨.polynomial 80, [81, 50, 75, 18, 49, 48, 45], ⟨478, true, (205901/1000000)⟩⟩, ⟨.polynomial 81, [10, 30, 45, 48, 96, 90, 46], ⟨47, true, (256037/1000000)⟩⟩, ⟨.polynomial 101, [44, 90, 54, 88, 84, 42, 27], ⟨369, true, (84441/500000)⟩⟩, ⟨.polynomial 102, [12, 87, 85, 29, 24, 44, 74], ⟨357, true, (13507/62500)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (13507/62500)⟩, ⟨369, true, (84441/500000)⟩, ⟨47, true, (256037/1000000)⟩, ⟨478, true, (205901/1000000)⟩, ⟨467, true, (169753/1000000)⟩, ⟨67, true, (1863/8000)⟩, ⟨179, true, (191/2000)⟩, ⟨157, true, (93109/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 82, [14, 88, 82, 45, 86, 33, 34], ⟨149, true, (51191/250000)⟩⟩, ⟨.polynomial 103, [83, 93, 22, 16, 12, 21, 50], ⟨469, true, (235679/1000000)⟩⟩, ⟨.polynomial 83, [105, 82, 98, 26, 62, 55, 73], ⟨46, true, (2781/20000)⟩⟩, ⟨.polynomial 94, [16, 81, 51, 101, 102, 87, 39], ⟨568, true, (119389/1000000)⟩⟩, ⟨.polynomial 104, [50, 93, 92, 0, 15, 82, 38], ⟨689, true, (7063/50000)⟩⟩, ⟨.polynomial 105, [106, 45, 43, 100, 65, 11, 66], ⟨79, true, (18847/200000)⟩⟩, ⟨.polynomial 84, [28, 12, 20, 94, 99, 52, 55], ⟨479, true, (192389/1000000)⟩⟩, ⟨.polynomial 85, [25, 95, 70, 53, 61, 13, 56], ⟨789, true, (172837/1000000)⟩⟩]
def state32 : List Endpoint := [⟨789, true, (172837/1000000)⟩, ⟨479, true, (192389/1000000)⟩, ⟨79, true, (18847/200000)⟩, ⟨689, true, (7063/50000)⟩, ⟨568, true, (119389/1000000)⟩, ⟨46, true, (2781/20000)⟩, ⟨469, true, (235679/1000000)⟩, ⟨149, true, (51191/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨789, true, (172837/1000000)⟩, ⟨479, true, (192389/1000000)⟩, ⟨79, true, (18847/200000)⟩, ⟨689, true, (7063/50000)⟩, ⟨568, true, (119389/1000000)⟩, ⟨46, true, (2781/20000)⟩, ⟨469, true, (235679/1000000)⟩, ⟨149, true, (51191/250000)⟩, ⟨357, true, (13507/62500)⟩, ⟨369, true, (84441/500000)⟩, ⟨47, true, (256037/1000000)⟩, ⟨478, true, (205901/1000000)⟩, ⟨467, true, (169753/1000000)⟩, ⟨67, true, (1863/8000)⟩, ⟨179, true, (191/2000)⟩, ⟨157, true, (93109/1000000)⟩, ⟨17, true, (84603/500000)⟩, ⟨15, false, (326167/500000)⟩, ⟨589, true, (145899/1000000)⟩, ⟨56, true, (19413/62500)⟩, ⟨145, true, (19447/125000)⟩, ⟨456, true, (153363/1000000)⟩, ⟨36, true, (95511/500000)⟩, ⟨239, true, (3437/8000)⟩, ⟨18, true, (112939/200000)⟩, ⟨37, true, (19069/62500)⟩, ⟨27, true, (1159/10000)⟩, ⟨347, false, (569161/1000000)⟩, ⟨567, true, (70861/500000)⟩, ⟨679, true, (23401/200000)⟩, ⟨579, true, (2979/25000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (52510538899/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 31, 32, 38, 39, 43, 45, 48, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [73, 0, 70, 65, 26, 18, 46], ⟨257, true, (12733/100000)⟩⟩, ⟨.polynomial 39, [23, 6, 64], ⟨34, true, (13221/31250)⟩⟩, ⟨.polynomial 86, [12, 18, 58], ⟨14, true, (518243/1000000)⟩⟩, ⟨.polynomial 95, [73, 19, 18], ⟨15, true, (71063/200000)⟩⟩, ⟨.polynomial 41, [23, 73, 8], ⟨58, true, (522997/1000000)⟩⟩, ⟨.polynomial 106, [75, 7, 35], ⟨59, true, (61279/200000)⟩⟩, ⟨.polynomial 43, [19, 75, 56], ⟨78, true, (3351/8000)⟩⟩, ⟨.polynomial 44, [20, 9, 36], ⟨69, true, (88823/200000)⟩⟩]
def state33 : List Endpoint := [⟨69, true, (88823/200000)⟩, ⟨78, true, (3351/8000)⟩, ⟨59, true, (61279/200000)⟩, ⟨58, true, (522997/1000000)⟩, ⟨15, true, (71063/200000)⟩, ⟨14, true, (518243/1000000)⟩, ⟨34, true, (13221/31250)⟩, ⟨257, true, (12733/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 87, [74, 50, 8], ⟨278, false, (305329/500000)⟩⟩, ⟨.polynomial 50, [72, 70, 30], ⟨345, true, (339363/1000000)⟩⟩, ⟨.polynomial 50, [51, 71, 31], ⟨346, false, (108801/500000)⟩⟩, ⟨.polynomial 107, [74, 20, 17], ⟨349, true, (497561/1000000)⟩⟩, ⟨.polynomial 52, [73, 72, 16], ⟨358, true, (305389/1000000)⟩⟩, ⟨.polynomial 55, [69, 25, 66], ⟨146, true, (355753/1000000)⟩⟩, ⟨.polynomial 56, [70, 25, 65], ⟨148, true, (391901/1000000)⟩⟩, ⟨.polynomial 57, [30, 43, 68], ⟨156, true, (327831/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (327831/1000000)⟩, ⟨148, true, (391901/1000000)⟩, ⟨146, true, (355753/1000000)⟩, ⟨358, true, (305389/1000000)⟩, ⟨349, true, (497561/1000000)⟩, ⟨346, false, (108801/500000)⟩, ⟨345, true, (339363/1000000)⟩, ⟨278, false, (305329/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 108, [69, 30, 45], ⟨169, true, (61101/200000)⟩⟩, ⟨.polynomial 109, [7, 44], ⟨457, true, (150553/1000000)⟩⟩, ⟨.polynomial 62, [14], ⟨13, true, (71063/200000)⟩⟩, ⟨.polynomial 63, [39], ⟨134, false, (105553/125000)⟩⟩, ⟨.polynomial 64, [10], ⟨135, false, (660637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [70, 80, 23, 46, 16, 8, 39], ⟨578, true, (206007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [70, 78, 38, 32, 16, 79, 76], ⟨579, true, (23871/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [40, 38, 39, 93, 21, 13, 87], ⟨347, true, (401869/1000000)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (401869/1000000)⟩, ⟨579, true, (23871/200000)⟩, ⟨578, true, (206007/1000000)⟩, ⟨135, false, (660637/1000000)⟩, ⟨134, false, (105553/125000)⟩, ⟨13, true, (71063/200000)⟩, ⟨457, true, (150553/1000000)⟩, ⟨169, true, (61101/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [41, 39, 40, 94, 46, 85, 60], ⟨367, true, (64441/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 40, 41, 95, 30, 46, 11], ⟨467, true, (21707/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 29, 18, 95, 101, 94, 49], ⟨236, true, (128717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 27, 29, 20, 102, 95, 50], ⟨237, true, (15867/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [73, 91, 95, 1, 27, 36, 10], ⟨567, true, (144369/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [70, 50, 90, 92, 27, 100], ⟨36, true, (192249/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [71, 51, 91, 93, 10, 50], ⟨146, false, (474717/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [72, 52, 92, 94, 10, 65], ⟨156, false, (45713/100000)⟩⟩]
def state36 : List Endpoint := [⟨156, false, (45713/100000)⟩, ⟨146, false, (474717/1000000)⟩, ⟨36, true, (192249/1000000)⟩, ⟨567, true, (144369/1000000)⟩, ⟨237, true, (15867/62500)⟩, ⟨236, true, (128717/1000000)⟩, ⟨467, true, (21707/125000)⟩, ⟨367, true, (64441/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [73, 53, 93, 95, 91, 33, 9], ⟨679, true, (29551/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [13, 19, 69, 96, 23, 53], ⟨456, true, (80053/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,1, true⟩, [73, 38, 94, 95, 15, 30, 58], ⟨16, true, (99321/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [4, 88, 9, 91, 83, 40], ⟨47, false, (215359/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [5, 89, 10, 92, 33, 1], ⟨17, true, (179357/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [6, 90, 11, 93, 17, 26], ⟨347, false, (278099/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 91, 12, 94, 28, 17, 99], ⟨357, false, (317089/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 92, 13, 95, 103, 75], ⟨137, true, (9213/50000)⟩⟩]
def state37 : List Endpoint := [⟨137, true, (9213/50000)⟩, ⟨357, false, (317089/1000000)⟩, ⟨347, false, (278099/500000)⟩, ⟨17, true, (179357/1000000)⟩, ⟨47, false, (215359/500000)⟩, ⟨16, true, (99321/250000)⟩, ⟨456, true, (80053/500000)⟩, ⟨679, true, (29551/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨137, true, (9213/50000)⟩, ⟨357, false, (317089/1000000)⟩, ⟨347, false, (278099/500000)⟩, ⟨17, true, (179357/1000000)⟩, ⟨47, false, (215359/500000)⟩, ⟨16, true, (99321/250000)⟩, ⟨456, true, (80053/500000)⟩, ⟨679, true, (29551/250000)⟩, ⟨156, false, (45713/100000)⟩, ⟨146, false, (474717/1000000)⟩, ⟨36, true, (192249/1000000)⟩, ⟨567, true, (144369/1000000)⟩, ⟨237, true, (15867/62500)⟩, ⟨467, true, (21707/125000)⟩, ⟨367, true, (64441/500000)⟩, ⟨347, true, (401869/1000000)⟩, ⟨579, true, (23871/200000)⟩, ⟨578, true, (206007/1000000)⟩, ⟨135, false, (660637/1000000)⟩, ⟨134, false, (105553/125000)⟩, ⟨13, true, (71063/200000)⟩, ⟨457, true, (150553/1000000)⟩, ⟨169, true, (61101/200000)⟩, ⟨156, true, (327831/1000000)⟩, ⟨148, true, (391901/1000000)⟩, ⟨146, true, (355753/1000000)⟩, ⟨358, true, (305389/1000000)⟩, ⟨349, true, (497561/1000000)⟩, ⟨278, false, (305329/500000)⟩, ⟨78, true, (3351/8000)⟩, ⟨789, true, (172837/1000000)⟩, ⟨79, true, (18847/200000)⟩, ⟨46, true, (2781/20000)⟩, ⟨149, true, (51191/250000)⟩, ⟨357, true, (13507/62500)⟩, ⟨47, true, (256037/1000000)⟩, ⟨145, true, (19447/125000)⟩, ⟨469, false, (475949/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, true, (86511/200000)⟩, ⟨136, true, (49311/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨349, false, (10402022333/12600200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 33, 40, 42, 45, 47, 48, 50, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [9, 57, 13, 60, 36, 23], ⟨157, true, (47351/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [10, 58, 14, 61, 34, 23], ⟨179, true, (24991/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [10, 59, 13, 1, 78, 77, 40], ⟨27, true, (7271/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [11, 60, 14, 2, 77, 23, 13], ⟨37, true, (39211/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [12, 61, 15, 3, 44, 47], ⟨457, false, (237939/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,9, true⟩, [13, 62, 16, 4, 66, 49, 42], ⟨479, false, (5569/15625)⟩⟩, ⟨.polynomial 65, [16, 38, 73], ⟨34, true, (424299/1000000)⟩⟩, ⟨.polynomial 89, [42, 10, 67], ⟨14, true, (264197/500000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (264197/500000)⟩, ⟨34, true, (424299/1000000)⟩, ⟨479, false, (5569/15625)⟩, ⟨457, false, (237939/1000000)⟩, ⟨37, true, (39211/125000)⟩, ⟨27, true, (7271/62500)⟩, ⟨179, true, (24991/250000)⟩, ⟨157, true, (47351/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 67, [81, 39, 24], ⟨59, true, (30659/100000)⟩⟩, ⟨.polynomial 68, [14, 81, 65], ⟨18, true, (145821/250000)⟩⟩, ⟨.polynomial 70, [22, 79, 73], ⟨239, true, (6873/15625)⟩⟩, ⟨.polynomial 0, [78, 76, 17], ⟨345, true, (173053/500000)⟩⟩, ⟨.polynomial 110, [79, 54, 37], ⟨134, true, (173827/250000)⟩⟩, ⟨.polynomial 96, [13, 76, 11], ⟨139, true, (47153/125000)⟩⟩, ⟨.polynomial 71, [74, 27, 71], ⟨146, true, (44957/125000)⟩⟩, ⟨.polynomial 74, [14, 32, 70], ⟨158, true, (393709/1000000)⟩⟩]
def state39 : List Endpoint := [⟨158, true, (393709/1000000)⟩, ⟨146, true, (44957/125000)⟩, ⟨139, true, (47153/125000)⟩, ⟨134, true, (173827/250000)⟩, ⟨345, true, (173053/500000)⟩, ⟨239, true, (6873/15625)⟩, ⟨18, true, (145821/250000)⟩, ⟨59, true, (30659/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 90, [73, 14, 23], ⟨169, true, (4862/15625)⟩⟩, ⟨.polynomial 5, [10, 82, 91, 84, 64], ⟨36, true, (38499/200000)⟩⟩, ⟨.polynomial 7, [5, 83, 85, 84, 65], ⟨136, true, (246817/1000000)⟩⟩, ⟨.polynomial 97, [7, 4, 86, 55, 38], ⟨456, true, (164547/1000000)⟩⟩, ⟨.polynomial 75, [8, 53, 7, 81, 66], ⟨145, true, (82087/500000)⟩⟩, ⟨.polynomial 111, [83, 54, 82, 45, 61], ⟨489, true, (181339/1000000)⟩⟩, ⟨.polynomial 76, [96, 43, 95, 10, 23], ⟨45, true, (178009/500000)⟩⟩, ⟨.polynomial 91, [11, 81, 89, 84, 63], ⟨359, true, (268101/1000000)⟩⟩]
def state40 : List Endpoint := [⟨359, true, (268101/1000000)⟩, ⟨45, true, (178009/500000)⟩, ⟨489, true, (181339/1000000)⟩, ⟨145, true, (82087/500000)⟩, ⟨456, true, (164547/1000000)⟩, ⟨136, true, (246817/1000000)⟩, ⟨36, true, (38499/200000)⟩, ⟨169, true, (4862/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 98, [77, 42, 44, 3, 11], ⟨15, false, (126309/200000)⟩⟩, ⟨.polynomial 92, [17, 82, 30, 85, 34], ⟨17, true, (90673/500000)⟩⟩, ⟨.polynomial 112, [13, 83, 7, 86, 35], ⟨137, true, (23071/125000)⟩⟩, ⟨.polynomial 100, [87, 10, 60, 84, 36], ⟨179, true, (50537/500000)⟩⟩, ⟨.polynomial 113, [25, 58, 57, 97, 56], ⟨79, true, (96719/1000000)⟩⟩, ⟨.polynomial 114, [44, 45, 92, 50, 30], ⟨479, true, (195423/1000000)⟩⟩, ⟨.polynomial 114, [31, 24, 93, 51, 45], ⟨579, false, (49277/200000)⟩⟩, ⟨.polynomial 115, [93, 2, 9, 104, 92, 60, 35], ⟨589, true, (1881/12500)⟩⟩]
def state41 : List Endpoint := [⟨589, true, (1881/12500)⟩, ⟨579, false, (49277/200000)⟩, ⟨479, true, (195423/1000000)⟩, ⟨79, true, (96719/1000000)⟩, ⟨179, true, (50537/500000)⟩, ⟨137, true, (23071/125000)⟩, ⟨17, true, (90673/500000)⟩, ⟨15, false, (126309/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨589, true, (1881/12500)⟩, ⟨579, false, (49277/200000)⟩, ⟨479, true, (195423/1000000)⟩, ⟨179, true, (50537/500000)⟩, ⟨137, true, (23071/125000)⟩, ⟨17, true, (90673/500000)⟩, ⟨15, false, (126309/200000)⟩, ⟨359, true, (268101/1000000)⟩, ⟨45, true, (178009/500000)⟩, ⟨145, true, (82087/500000)⟩, ⟨456, true, (164547/1000000)⟩, ⟨136, true, (246817/1000000)⟩, ⟨36, true, (38499/200000)⟩, ⟨158, true, (393709/1000000)⟩, ⟨146, true, (44957/125000)⟩, ⟨139, true, (47153/125000)⟩, ⟨134, true, (173827/250000)⟩, ⟨345, true, (173053/500000)⟩, ⟨239, true, (6873/15625)⟩, ⟨18, true, (145821/250000)⟩, ⟨59, true, (30659/100000)⟩, ⟨457, false, (237939/1000000)⟩, ⟨37, true, (39211/125000)⟩, ⟨27, true, (7271/62500)⟩, ⟨357, false, (317089/1000000)⟩, ⟨347, false, (278099/500000)⟩, ⟨47, false, (215359/500000)⟩, ⟨16, true, (99321/250000)⟩, ⟨679, true, (29551/250000)⟩, ⟨567, true, (144369/1000000)⟩, ⟨367, true, (64441/500000)⟩, ⟨347, true, (401869/1000000)⟩, ⟨579, true, (23871/200000)⟩, ⟨135, false, (660637/1000000)⟩, ⟨13, true, (71063/200000)⟩, ⟨457, true, (150553/1000000)⟩, ⟨148, true, (391901/1000000)⟩, ⟨358, true, (305389/1000000)⟩, ⟨349, true, (497561/1000000)⟩, ⟨78, true, (3351/8000)⟩, ⟨357, true, (13507/62500)⟩, ⟨26, true, (62827/500000)⟩, ⟨126, false, (616539/1000000)⟩, ⟨138, true, (86511/200000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 33, 34, 36, 37, 39, 43, 46, 47, 48, 50, 52, 53, 56, 58, 59, 61, 66, 70, 71, 73, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [53, 72, 39, 63, 70, 40, 45], ⟨67, true, (117363/500000)⟩⟩, ⟨.polynomial 93, [15, 41, 57, 18, 60, 64, 34], ⟨467, true, (179467/1000000)⟩⟩, ⟨.polynomial 80, [61, 39, 56, 19, 38, 42, 35], ⟨478, true, (109957/500000)⟩⟩, ⟨.polynomial 81, [11, 7, 38, 37, 74, 19, 36], ⟨47, true, (278317/1000000)⟩⟩, ⟨.polynomial 101, [36, 69, 6, 67, 64, 34, 25], ⟨369, true, (173407/1000000)⟩⟩, ⟨.polynomial 102, [56, 29, 13, 66, 65, 27, 36], ⟨59, false, (248201/500000)⟩⟩, ⟨.polynomial 102, [14, 67, 66, 28, 26, 37, 57], ⟨357, true, (22469/100000)⟩⟩, ⟨.polynomial 82, [16, 68, 64, 38, 67, 11, 31], ⟨149, true, (55037/250000)⟩⟩]
def state42 : List Endpoint := [⟨149, true, (55037/250000)⟩, ⟨357, true, (22469/100000)⟩, ⟨59, false, (248201/500000)⟩, ⟨369, true, (173407/1000000)⟩, ⟨47, true, (278317/1000000)⟩, ⟨478, true, (109957/500000)⟩, ⟨467, true, (179467/1000000)⟩, ⟨67, true, (117363/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 103, [65, 73, 23, 18, 15, 22, 41], ⟨469, true, (63251/250000)⟩⟩, ⟨.polynomial 116, [33, 60, 80, 47, 31, 69, 81], ⟨479, false, (347599/1000000)⟩⟩, ⟨.polynomial 117, [18, 13, 70, 15, 30, 69, 61], ⟨157, true, (19711/200000)⟩⟩, ⟨.polynomial 83, [86, 66, 79, 30, 52, 47, 58], ⟨46, true, (143533/1000000)⟩⟩, ⟨.polynomial 94, [20, 65, 47, 82, 83, 70, 38], ⟨568, true, (64729/500000)⟩⟩, ⟨.polynomial 104, [45, 75, 74, 0, 20, 66, 37], ⟨689, true, (151607/1000000)⟩⟩, ⟨.polynomial 105, [87, 42, 41, 81, 55, 17, 56], ⟨79, true, (24589/250000)⟩⟩, ⟨.polynomial 84, [32, 18, 24, 76, 31, 47, 48], ⟨479, true, (100841/500000)⟩⟩]
def state43 : List Endpoint := [⟨479, true, (100841/500000)⟩, ⟨79, true, (24589/250000)⟩, ⟨689, true, (151607/1000000)⟩, ⟨568, true, (64729/500000)⟩, ⟨46, true, (143533/1000000)⟩, ⟨157, true, (19711/200000)⟩, ⟨479, false, (347599/1000000)⟩, ⟨469, true, (63251/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 85, [29, 77, 59, 48, 53, 19, 49], ⟨789, true, (90147/500000)⟩⟩, ⟨.polynomial 38, [91, 0, 88, 83, 40, 17, 67], ⟨257, true, (64747/500000)⟩⟩, ⟨.polynomial 39, [30, 6, 83], ⟨34, true, (107257/250000)⟩⟩, ⟨.polynomial 118, [45, 90, 40], ⟨45, false, (575657/1000000)⟩⟩, ⟨.polynomial 86, [16, 25, 79], ⟨14, true, (552663/1000000)⟩⟩, ⟨.polynomial 95, [92, 26, 10], ⟨15, true, (372901/1000000)⟩⟩, ⟨.polynomial 106, [93, 7, 54], ⟨59, true, (310711/1000000)⟩⟩, ⟨.polynomial 44, [22, 8, 51], ⟨69, true, (225643/500000)⟩⟩]
def state44 : List Endpoint := [⟨69, true, (225643/500000)⟩, ⟨59, true, (310711/1000000)⟩, ⟨15, true, (372901/1000000)⟩, ⟨14, true, (552663/1000000)⟩, ⟨45, false, (575657/1000000)⟩, ⟨34, true, (107257/250000)⟩, ⟨257, true, (64747/500000)⟩, ⟨789, true, (90147/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨69, true, (225643/500000)⟩, ⟨59, true, (310711/1000000)⟩, ⟨15, true, (372901/1000000)⟩, ⟨14, true, (552663/1000000)⟩, ⟨45, false, (575657/1000000)⟩, ⟨34, true, (107257/250000)⟩, ⟨257, true, (64747/500000)⟩, ⟨479, true, (100841/500000)⟩, ⟨79, true, (24589/250000)⟩, ⟨689, true, (151607/1000000)⟩, ⟨568, true, (64729/500000)⟩, ⟨46, true, (143533/1000000)⟩, ⟨157, true, (19711/200000)⟩, ⟨479, false, (347599/1000000)⟩, ⟨469, true, (63251/250000)⟩, ⟨149, true, (55037/250000)⟩, ⟨357, true, (22469/100000)⟩, ⟨59, false, (248201/500000)⟩, ⟨369, true, (173407/1000000)⟩, ⟨47, true, (278317/1000000)⟩, ⟨478, true, (109957/500000)⟩, ⟨467, true, (179467/1000000)⟩, ⟨579, false, (49277/200000)⟩, ⟨17, true, (90673/500000)⟩, ⟨15, false, (126309/200000)⟩, ⟨145, true, (82087/500000)⟩, ⟨456, true, (164547/1000000)⟩, ⟨136, true, (246817/1000000)⟩, ⟨36, true, (38499/200000)⟩, ⟨146, true, (44957/125000)⟩, ⟨239, true, (6873/15625)⟩, ⟨18, true, (145821/250000)⟩, ⟨357, false, (317089/1000000)⟩, ⟨347, false, (278099/500000)⟩, ⟨567, true, (144369/1000000)⟩, ⟨26, true, (62827/500000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 29, 30, 33, 34, 35, 36, 38, 42, 43, 48, 49, 53, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 50, [57, 55, 26], ⟨345, true, (350547/1000000)⟩⟩, ⟨.polynomial 50, [39, 56, 27], ⟨346, false, (103209/500000)⟩⟩, ⟨.polynomial 51, [59, 29, 31], ⟨134, true, (699473/1000000)⟩⟩, ⟨.polynomial 107, [60, 21, 17], ⟨349, true, (519411/1000000)⟩⟩, ⟨.polynomial 119, [37, 57, 17], ⟨349, false, (810797/1000000)⟩⟩, ⟨.polynomial 120, [37, 58, 27], ⟨359, false, (235237/500000)⟩⟩, ⟨.polynomial 55, [57, 27, 54], ⟨146, true, (365467/1000000)⟩⟩, ⟨.polynomial 56, [58, 27, 53], ⟨148, true, (202957/500000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (202957/500000)⟩, ⟨146, true, (365467/1000000)⟩, ⟨359, false, (235237/500000)⟩, ⟨349, false, (810797/1000000)⟩, ⟨349, true, (519411/1000000)⟩, ⟨134, true, (699473/1000000)⟩, ⟨346, false, (103209/500000)⟩, ⟨345, true, (350547/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 57, [20, 42, 56], ⟨156, true, (83981/250000)⟩⟩, ⟨.polynomial 109, [8, 42], ⟨457, true, (159957/1000000)⟩⟩, ⟨.polynomial 62, [12], ⟨13, true, (372901/1000000)⟩⟩, ⟨.polynomial 63, [36], ⟨134, false, (417913/500000)⟩⟩, ⟨.polynomial 63, [9], ⟨145, false, (300527/1000000)⟩⟩, ⟨.polynomial 64, [12], ⟨135, false, (649453/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 65, 37, 33, 15, 66, 63], ⟨579, true, (119889/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [39, 27, 38, 77, 20, 14, 12], ⟨347, true, (12943/31250)⟩⟩]
def state46 : List Endpoint := [⟨347, true, (12943/31250)⟩, ⟨579, true, (119889/1000000)⟩, ⟨135, false, (649453/1000000)⟩, ⟨145, false, (300527/1000000)⟩, ⟨134, false, (417913/500000)⟩, ⟨13, true, (372901/1000000)⟩, ⟨457, true, (159957/1000000)⟩, ⟨156, true, (83981/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [40, 28, 39, 78, 27, 42, 9], ⟨467, true, (22781/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,6, false⟩, [34, 2, 25, 79, 45, 72, 35], ⟨367, true, (132093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [60, 27, 18, 79, 84, 78, 48], ⟨236, true, (32451/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 76, 78, 0, 25, 35, 9], ⟨567, true, (148899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [58, 46, 75, 77, 25, 83], ⟨36, true, (193443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [59, 47, 76, 78, 18, 77], ⟨136, true, (61913/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [60, 48, 77, 79, 10, 47], ⟨146, false, (233921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [61, 49, 78, 80, 9, 10], ⟨156, false, (112333/250000)⟩⟩]
def state47 : List Endpoint := [⟨156, false, (112333/250000)⟩, ⟨146, false, (233921/500000)⟩, ⟨136, true, (61913/250000)⟩, ⟨36, true, (193443/1000000)⟩, ⟨567, true, (148899/1000000)⟩, ⟨236, true, (32451/250000)⟩, ⟨367, true, (132093/1000000)⟩, ⟨467, true, (22781/125000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [62, 50, 79, 81, 77, 31, 9], ⟨679, true, (60087/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [13, 18, 3, 82, 24, 50], ⟨456, true, (21443/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,1, true⟩, [63, 36, 80, 81, 15, 28, 57], ⟨16, true, (415071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,4, true⟩, [4, 75, 10, 78, 71, 38], ⟨47, false, (425091/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [5, 76, 11, 79, 31, 1], ⟨17, true, (192371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [6, 77, 12, 80, 17, 27], ⟨347, false, (6807/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 78, 13, 81, 29, 16, 85], ⟨357, false, (7577/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [8, 79, 14, 82, 8], ⟨467, false, (140921/500000)⟩⟩]
def state48 : List Endpoint := [⟨467, false, (140921/500000)⟩, ⟨357, false, (7577/25000)⟩, ⟨347, false, (6807/12500)⟩, ⟨17, true, (192371/1000000)⟩, ⟨47, false, (425091/1000000)⟩, ⟨16, true, (415071/1000000)⟩, ⟨456, true, (21443/125000)⟩, ⟨679, true, (60087/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨467, false, (140921/500000)⟩, ⟨357, false, (7577/25000)⟩, ⟨347, false, (6807/12500)⟩, ⟨17, true, (192371/1000000)⟩, ⟨47, false, (425091/1000000)⟩, ⟨16, true, (415071/1000000)⟩, ⟨456, true, (21443/125000)⟩, ⟨679, true, (60087/500000)⟩, ⟨156, false, (112333/250000)⟩, ⟨146, false, (233921/500000)⟩, ⟨136, true, (61913/250000)⟩, ⟨36, true, (193443/1000000)⟩, ⟨567, true, (148899/1000000)⟩, ⟨367, true, (132093/1000000)⟩, ⟨467, true, (22781/125000)⟩, ⟨347, true, (12943/31250)⟩, ⟨579, true, (119889/1000000)⟩, ⟨135, false, (649453/1000000)⟩, ⟨145, false, (300527/1000000)⟩, ⟨134, false, (417913/500000)⟩, ⟨13, true, (372901/1000000)⟩, ⟨457, true, (159957/1000000)⟩, ⟨156, true, (83981/250000)⟩, ⟨148, true, (202957/500000)⟩, ⟨146, true, (365467/1000000)⟩, ⟨359, false, (235237/500000)⟩, ⟨349, false, (810797/1000000)⟩, ⟨349, true, (519411/1000000)⟩, ⟨45, false, (575657/1000000)⟩, ⟨79, true, (24589/250000)⟩, ⟨46, true, (143533/1000000)⟩, ⟨149, true, (55037/250000)⟩, ⟨357, true, (22469/100000)⟩, ⟨47, true, (278317/1000000)⟩, ⟨145, true, (82087/500000)⟩, ⟨26, true, (62827/500000)⟩, ⟨456, false, (55593/200000)⟩, ⟨358, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 36, 40, 43, 47, 48, 51, 57, 67, 68, 69, 70, 71, 72, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [9, 45, 14, 48, 34, 22], ⟨157, true, (24853/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [9, 46, 13, 0, 60, 21, 12], ⟨37, true, (323819/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, true⟩, [10, 47, 14, 1, 20, 38], ⟨457, false, (46667/200000)⟩⟩, ⟨.polynomial 65, [14, 33, 57], ⟨34, true, (53747/125000)⟩⟩, ⟨.polynomial 89, [37, 7, 52], ⟨14, true, (70461/125000)⟩⟩, ⟨.polynomial 67, [63, 34, 21], ⟨59, true, (62249/200000)⟩⟩, ⟨.polynomial 68, [11, 63, 50], ⟨18, true, (601071/1000000)⟩⟩, ⟨.polynomial 0, [61, 59, 13], ⟨345, true, (44693/125000)⟩⟩]
def state49 : List Endpoint := [⟨345, true, (44693/125000)⟩, ⟨18, true, (601071/1000000)⟩, ⟨59, true, (62249/200000)⟩, ⟨14, true, (70461/125000)⟩, ⟨34, true, (53747/125000)⟩, ⟨457, false, (46667/200000)⟩, ⟨37, true, (323819/1000000)⟩, ⟨157, true, (24853/250000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 110, [62, 18, 32], ⟨134, true, (706119/1000000)⟩⟩, ⟨.polynomial 71, [57, 23, 54], ⟨146, true, (46031/125000)⟩⟩, ⟨.polynomial 5, [6, 62, 69, 64, 48], ⟨36, true, (193633/1000000)⟩⟩, ⟨.polynomial 7, [2, 63, 65, 64, 49], ⟨136, true, (31123/125000)⟩⟩, ⟨.polynomial 97, [4, 2, 66, 46, 31], ⟨456, true, (175793/1000000)⟩⟩, ⟨.polynomial 75, [5, 44, 4, 62, 39], ⟨145, true, (178073/1000000)⟩⟩, ⟨.polynomial 76, [73, 35, 72, 6, 15], ⟨45, true, (49077/125000)⟩⟩, ⟨.polynomial 9, [74, 64, 9, 7, 43], ⟨359, true, (55983/200000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (55983/200000)⟩, ⟨45, true, (49077/125000)⟩, ⟨145, true, (178073/1000000)⟩, ⟨456, true, (175793/1000000)⟩, ⟨136, true, (31123/125000)⟩, ⟨36, true, (193633/1000000)⟩, ⟨146, true, (46031/125000)⟩, ⟨134, true, (706119/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 91, [41, 34, 69, 65, 8], ⟨159, false, (128011/500000)⟩⟩, ⟨.polynomial 98, [59, 34, 37, 3, 8], ⟨15, false, (598521/1000000)⟩⟩, ⟨.polynomial 92, [13, 63, 23, 66, 27], ⟨17, true, (97281/500000)⟩⟩, ⟨.polynomial 112, [10, 64, 7, 67, 28], ⟨137, true, (9493/50000)⟩⟩, ⟨.polynomial 114, [35, 36, 70, 41, 21], ⟨479, true, (212917/1000000)⟩⟩, ⟨.polynomial 121, [69, 28, 0, 66, 21], ⟨179, true, (10991/100000)⟩⟩, ⟨.polynomial 122, [27, 54, 67, 81, 3, 74, 39], ⟨67, true, (12411/50000)⟩⟩, ⟨.polynomial 93, [13, 55, 68, 15, 71, 75, 40], ⟨467, true, (95959/500000)⟩⟩]
def state51 : List Endpoint := [⟨467, true, (95959/500000)⟩, ⟨67, true, (12411/50000)⟩, ⟨179, true, (10991/100000)⟩, ⟨479, true, (212917/1000000)⟩, ⟨137, true, (9493/50000)⟩, ⟨17, true, (97281/500000)⟩, ⟨15, false, (598521/1000000)⟩, ⟨159, false, (128011/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 81, [9, 4, 45, 44, 82, 15, 41], ⟨47, true, (153867/500000)⟩⟩, ⟨.polynomial 101, [41, 79, 4, 77, 74, 38, 22], ⟨369, true, (92647/500000)⟩⟩, ⟨.polynomial 102, [67, 27, 11, 76, 75, 24, 41], ⟨59, false, (110809/250000)⟩⟩, ⟨.polynomial 102, [12, 77, 76, 25, 21, 42, 68], ⟨357, true, (11843/50000)⟩⟩, ⟨.polynomial 82, [14, 78, 74, 43, 77, 8, 29], ⟨149, true, (239989/1000000)⟩⟩, ⟨.polynomial 31, [88, 77, 87, 20, 27, 15, 30], ⟨14, true, (142853/250000)⟩⟩, ⟨.polynomial 116, [31, 71, 88, 57, 28, 79, 89], ⟨479, false, (12819/40000)⟩⟩, ⟨.polynomial 117, [16, 9, 80, 12, 25, 79, 72], ⟨157, true, (27313/250000)⟩⟩]
def state52 : List Endpoint := [⟨157, true, (27313/250000)⟩, ⟨479, false, (12819/40000)⟩, ⟨14, true, (142853/250000)⟩, ⟨149, true, (239989/1000000)⟩, ⟨357, true, (11843/50000)⟩, ⟨59, false, (110809/250000)⟩, ⟨369, true, (92647/500000)⟩, ⟨47, true, (153867/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨157, true, (27313/250000)⟩, ⟨479, false, (12819/40000)⟩, ⟨14, true, (142853/250000)⟩, ⟨149, true, (239989/1000000)⟩, ⟨357, true, (11843/50000)⟩, ⟨59, false, (110809/250000)⟩, ⟨369, true, (92647/500000)⟩, ⟨47, true, (153867/500000)⟩, ⟨467, true, (95959/500000)⟩, ⟨67, true, (12411/50000)⟩, ⟨179, true, (10991/100000)⟩, ⟨479, true, (212917/1000000)⟩, ⟨137, true, (9493/50000)⟩, ⟨17, true, (97281/500000)⟩, ⟨15, false, (598521/1000000)⟩, ⟨159, false, (128011/500000)⟩, ⟨359, true, (55983/200000)⟩, ⟨45, true, (49077/125000)⟩, ⟨145, true, (178073/1000000)⟩, ⟨456, true, (175793/1000000)⟩, ⟨136, true, (31123/125000)⟩, ⟨36, true, (193633/1000000)⟩, ⟨146, true, (46031/125000)⟩, ⟨134, true, (706119/1000000)⟩, ⟨345, true, (44693/125000)⟩, ⟨18, true, (601071/1000000)⟩, ⟨59, true, (62249/200000)⟩, ⟨457, false, (46667/200000)⟩, ⟨347, false, (6807/12500)⟩, ⟨47, false, (425091/1000000)⟩, ⟨679, true, (60087/500000)⟩, ⟨579, true, (119889/1000000)⟩, ⟨135, false, (649453/1000000)⟩, ⟨457, true, (159957/1000000)⟩, ⟨148, true, (202957/500000)⟩, ⟨26, true, (62827/500000)⟩, ⟨358, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨128, false, (13136452543/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (2198177667/12600200000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 34, 36, 39, 48, 49, 53, 55, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [60, 43, 55, 25, 35, 34, 38], ⟨46, true, (147627/1000000)⟩⟩, ⟨.polynomial 123, [18, 31, 49, 10, 27, 9, 41], ⟨567, true, (4921/31250)⟩⟩, ⟨.polynomial 94, [19, 44, 35, 58, 59, 48, 31], ⟨568, true, (35309/250000)⟩⟩, ⟨.polynomial 124, [63, 13, 5, 57, 62, 14, 42], ⟨79, true, (105097/1000000)⟩⟩, ⟨.polynomial 84, [28, 14, 22, 53, 27, 35, 36], ⟨479, true, (216357/1000000)⟩⟩, ⟨.polynomial 39, [26, 4, 58], ⟨34, true, (21713/50000)⟩⟩, ⟨.polynomial 118, [35, 63, 33], ⟨45, false, (282713/500000)⟩⟩, ⟨.polynomial 86, [14, 20, 54], ⟨14, true, (18603/31250)⟩⟩]
def state53 : List Endpoint := [⟨14, true, (18603/31250)⟩, ⟨45, false, (282713/500000)⟩, ⟨34, true, (21713/50000)⟩, ⟨479, true, (216357/1000000)⟩, ⟨79, true, (105097/1000000)⟩, ⟨568, true, (35309/250000)⟩, ⟨567, true, (4921/31250)⟩, ⟨46, true, (147627/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 95, [65, 21, 8], ⟨15, true, (198407/500000)⟩⟩, ⟨.polynomial 106, [66, 5, 40], ⟨59, true, (158993/500000)⟩⟩, ⟨.polynomial 50, [63, 61, 29], ⟨345, true, (361793/1000000)⟩⟩, ⟨.polynomial 51, [64, 31, 33], ⟨134, true, (88779/125000)⟩⟩, ⟨.polynomial 119, [40, 61, 13], ⟨349, false, (154407/200000)⟩⟩, ⟨.polynomial 125, [45, 29, 28], ⟨139, false, (15639/25000)⟩⟩, ⟨.polynomial 55, [61, 22, 58], ⟨146, true, (188959/500000)⟩⟩, ⟨.polynomial 57, [15, 13, 59], ⟨156, true, (89931/250000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (89931/250000)⟩, ⟨146, true, (188959/500000)⟩, ⟨139, false, (15639/25000)⟩, ⟨349, false, (154407/200000)⟩, ⟨134, true, (88779/125000)⟩, ⟨345, true, (361793/1000000)⟩, ⟨59, true, (158993/500000)⟩, ⟨15, true, (198407/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 109, [5, 44], ⟨457, true, (42301/250000)⟩⟩, ⟨.polynomial 62, [8], ⟨13, true, (198407/500000)⟩⟩, ⟨.polynomial 63, [36], ⟨134, false, (821927/1000000)⟩⟩, ⟨.polynomial 63, [7], ⟨145, false, (36221/125000)⟩⟩, ⟨.polynomial 64, [9], ⟨135, false, (638207/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [62, 68, 34, 28, 11, 69, 66], ⟨579, true, (120787/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [36, 22, 35, 79, 16, 11, 10], ⟨347, true, (214581/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [37, 23, 36, 80, 22, 42, 8], ⟨467, true, (96283/500000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (96283/500000)⟩, ⟨347, true, (214581/500000)⟩, ⟨579, true, (120787/1000000)⟩, ⟨135, false, (638207/1000000)⟩, ⟨145, false, (36221/125000)⟩, ⟨134, false, (821927/1000000)⟩, ⟨13, true, (198407/500000)⟩, ⟨457, true, (42301/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨467, true, (96283/500000)⟩, ⟨347, true, (214581/500000)⟩, ⟨579, true, (120787/1000000)⟩, ⟨135, false, (638207/1000000)⟩, ⟨145, false, (36221/125000)⟩, ⟨134, false, (821927/1000000)⟩, ⟨13, true, (198407/500000)⟩, ⟨457, true, (42301/250000)⟩, ⟨156, true, (89931/250000)⟩, ⟨146, true, (188959/500000)⟩, ⟨139, false, (15639/25000)⟩, ⟨349, false, (154407/200000)⟩, ⟨134, true, (88779/125000)⟩, ⟨345, true, (361793/1000000)⟩, ⟨15, true, (198407/500000)⟩, ⟨14, true, (18603/31250)⟩, ⟨45, false, (282713/500000)⟩, ⟨34, true, (21713/50000)⟩, ⟨479, true, (216357/1000000)⟩, ⟨79, true, (105097/1000000)⟩, ⟨568, true, (35309/250000)⟩, ⟨46, true, (147627/1000000)⟩, ⟨149, true, (239989/1000000)⟩, ⟨357, true, (11843/50000)⟩, ⟨59, false, (110809/250000)⟩, ⟨369, true, (92647/500000)⟩, ⟨47, true, (153867/500000)⟩, ⟨179, true, (10991/100000)⟩, ⟨137, true, (9493/50000)⟩, ⟨359, true, (55983/200000)⟩, ⟨145, true, (178073/1000000)⟩, ⟨456, true, (175793/1000000)⟩, ⟨36, true, (193633/1000000)⟩, ⟨18, true, (601071/1000000)⟩, ⟨358, false, (92793/200000)⟩, ⟨345, false, (92793/200000)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (107207/200000)⟩, ⟨346, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 27, 28, 29, 30, 31, 34, 36, 40, 42, 43, 45, 49, 60, 61, 64, 68, 69, 71, 72, 73, 74, 75, 76, 77, 81, 82] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,6, false⟩, [24, 2, 19, 46, 32, 43, 25], ⟨367, true, (34947/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [36, 32, 44, 46, 18, 48], ⟨36, true, (194491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [37, 33, 45, 47, 14, 46], ⟨136, true, (249809/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,1, true⟩, [38, 34, 46, 48, 8, 33], ⟨146, false, (456729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [39, 35, 47, 49, 7, 8], ⟨156, false, (220219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 7,9, true⟩, [40, 36, 48, 50, 46, 23, 7], ⟨679, true, (3853/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [11, 15, 3, 51, 11], ⟨136, false, (351009/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, false⟩, [12, 16, 4, 52, 20, 37], ⟨456, true, (186499/1000000)⟩⟩]
def state56 : List Endpoint := [⟨456, true, (186499/1000000)⟩, ⟨136, false, (351009/1000000)⟩, ⟨679, true, (3853/31250)⟩, ⟨156, false, (220219/500000)⟩, ⟨146, false, (456729/1000000)⟩, ⟨136, true, (249809/1000000)⟩, ⟨36, true, (194491/1000000)⟩, ⟨367, true, (34947/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [13, 17, 5, 53, 37, 48, 46], ⟨569, true, (89471/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,1, true⟩, [43, 29, 51, 52, 15, 23, 42], ⟨16, true, (109439/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 5,6, true⟩, [20, 37, 51, 38, 53, 18, 1], ⟨567, true, (9921/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [7, 48, 11, 50, 26, 1], ⟨17, true, (210351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [8, 49, 12, 51, 25, 15, 55], ⟨357, false, (4464/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 50, 13, 52, 25, 10], ⟨137, true, (39097/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,6, false⟩, [10, 51, 14, 53, 10], ⟨467, false, (270729/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,1, false⟩, [11, 52, 15, 54, 45, 23], ⟨157, true, (109507/1000000)⟩⟩]
def state57 : List Endpoint := [⟨157, true, (109507/1000000)⟩, ⟨467, false, (270729/1000000)⟩, ⟨137, true, (39097/200000)⟩, ⟨357, false, (4464/15625)⟩, ⟨17, true, (210351/1000000)⟩, ⟨567, true, (9921/62500)⟩, ⟨16, true, (109439/250000)⟩, ⟨569, true, (89471/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [11, 53, 5, 0, 63, 22, 14], ⟨37, true, (339527/1000000)⟩⟩, ⟨.polynomial 65, [15, 38, 62], ⟨34, true, (217559/500000)⟩⟩, ⟨.polynomial 89, [44, 6, 57], ⟨14, true, (122217/200000)⟩⟩, ⟨.polynomial 66, [65, 7, 3], ⟨15, true, (206429/500000)⟩⟩, ⟨.polynomial 67, [66, 39, 22], ⟨59, true, (79721/250000)⟩⟩, ⟨.polynomial 0, [66, 64, 13], ⟨345, true, (372499/1000000)⟩⟩, ⟨.polynomial 110, [67, 19, 31], ⟨134, true, (720727/1000000)⟩⟩, ⟨.polynomial 126, [46, 9, 7], ⟨135, true, (135463/250000)⟩⟩]
def state58 : List Endpoint := [⟨135, true, (135463/250000)⟩, ⟨134, true, (720727/1000000)⟩, ⟨345, true, (372499/1000000)⟩, ⟨59, true, (79721/250000)⟩, ⟨15, true, (206429/500000)⟩, ⟨14, true, (122217/200000)⟩, ⟨34, true, (217559/500000)⟩, ⟨37, true, (339527/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨135, true, (135463/250000)⟩, ⟨134, true, (720727/1000000)⟩, ⟨345, true, (372499/1000000)⟩, ⟨59, true, (79721/250000)⟩, ⟨15, true, (206429/500000)⟩, ⟨14, true, (122217/200000)⟩, ⟨34, true, (217559/500000)⟩, ⟨37, true, (339527/1000000)⟩, ⟨157, true, (109507/1000000)⟩, ⟨467, false, (270729/1000000)⟩, ⟨357, false, (4464/15625)⟩, ⟨567, true, (9921/62500)⟩, ⟨16, true, (109439/250000)⟩, ⟨136, false, (351009/1000000)⟩, ⟨679, true, (3853/31250)⟩, ⟨146, false, (456729/1000000)⟩, ⟨367, true, (34947/250000)⟩, ⟨467, true, (96283/500000)⟩, ⟨347, true, (214581/500000)⟩, ⟨579, true, (120787/1000000)⟩, ⟨135, false, (638207/1000000)⟩, ⟨134, false, (821927/1000000)⟩, ⟨13, true, (198407/500000)⟩, ⟨457, true, (42301/250000)⟩, ⟨349, false, (154407/200000)⟩, ⟨45, false, (282713/500000)⟩, ⟨149, true, (239989/1000000)⟩, ⟨357, true, (11843/50000)⟩, ⟨345, false, (92793/200000)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 17, 18, 20, 23, 24, 25, 26, 27, 29, 30, 31, 35, 40, 46, 47, 59, 60, 61, 63, 64, 65, 67, 69, 70, 71] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 71, [31, 17, 30], ⟨146, true, (189283/500000)⟩⟩, ⟨.polynomial 73, [9, 12, 31], ⟨156, true, (361243/1000000)⟩⟩, ⟨.polynomial 5, [8, 36, 39, 37, 30], ⟨36, true, (194663/1000000)⟩⟩, ⟨.polynomial 7, [4, 37, 38, 3, 31], ⟨136, true, (253079/1000000)⟩⟩, ⟨.polynomial 75, [6, 30, 5, 36, 28], ⟨145, true, (202611/1000000)⟩⟩, ⟨.polynomial 76, [42, 28, 41, 7, 15], ⟨45, true, (438723/1000000)⟩⟩, ⟨.polynomial 9, [43, 38, 9, 8, 31], ⟨359, true, (74561/250000)⟩⟩, ⟨.polynomial 127, [44, 26, 43, 0, 17], ⟨59, true, (32371/100000)⟩⟩]
def state59 : List Endpoint := [⟨59, true, (32371/100000)⟩, ⟨359, true, (74561/250000)⟩, ⟨45, true, (438723/1000000)⟩, ⟨145, true, (202611/1000000)⟩, ⟨136, true, (253079/1000000)⟩, ⟨36, true, (194663/1000000)⟩, ⟨156, true, (361243/1000000)⟩, ⟨146, true, (189283/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 92, [13, 38, 20, 39, 23], ⟨17, true, (106783/500000)⟩⟩, ⟨.polynomial 112, [10, 39, 5, 40, 24], ⟨137, true, (12393/62500)⟩⟩, ⟨.polynomial 12, [45, 8, 44, 9, 23], ⟨456, true, (49003/250000)⟩⟩, ⟨.polynomial 114, [29, 30, 44, 34, 21], ⟨479, true, (236521/1000000)⟩⟩, ⟨.polynomial 121, [43, 26, 0, 42, 21], ⟨179, true, (123603/1000000)⟩⟩, ⟨.polynomial 122, [25, 40, 43, 50, 4, 47, 33], ⟨67, true, (135849/500000)⟩⟩, ⟨.polynomial 93, [13, 41, 44, 16, 45, 48, 34], ⟨467, true, (208331/1000000)⟩⟩, ⟨.polynomial 102, [9, 48, 47, 22, 7, 33, 44], ⟨357, true, (255953/1000000)⟩⟩]
def state60 : List Endpoint := [⟨357, true, (255953/1000000)⟩, ⟨467, true, (208331/1000000)⟩, ⟨67, true, (135849/500000)⟩, ⟨179, true, (123603/1000000)⟩, ⟨479, true, (236521/1000000)⟩, ⟨456, true, (49003/250000)⟩, ⟨137, true, (12393/62500)⟩, ⟨17, true, (106783/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 30, [53, 15, 50, 21, 13, 11, 37], ⟨56, true, (182009/500000)⟩⟩, ⟨.polynomial 128, [36, 52, 50, 6, 10, 2, 27], ⟨469, true, (64121/200000)⟩⟩, ⟨.polynomial 129, [1, 6, 4, 50, 54, 0, 47], ⟨567, true, (21377/125000)⟩⟩, ⟨.polynomial 117, [13, 6, 51, 10, 11, 50, 48], ⟨157, true, (31553/250000)⟩⟩, ⟨.polynomial 130, [57, 50, 24, 36, 42, 1, 40], ⟨67, true, (34359/125000)⟩⟩, ⟨.polynomial 123, [15, 35, 53, 0, 13, 6, 50], ⟨567, true, (178179/1000000)⟩⟩, ⟨.polynomial 51, [57, 18, 21], ⟨134, true, (144929/200000)⟩⟩, ⟨.polynomial 131, [7, 13, 3], ⟨135, true, (580453/1000000)⟩⟩]
def state61 : List Endpoint := [⟨135, true, (580453/1000000)⟩, ⟨134, true, (144929/200000)⟩, ⟨567, true, (178179/1000000)⟩, ⟨67, true, (34359/125000)⟩, ⟨157, true, (31553/250000)⟩, ⟨567, true, (21377/125000)⟩, ⟨469, true, (64121/200000)⟩, ⟨56, true, (182009/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨135, true, (580453/1000000)⟩, ⟨134, true, (144929/200000)⟩, ⟨567, true, (178179/1000000)⟩, ⟨157, true, (31553/250000)⟩, ⟨467, true, (208331/1000000)⟩, ⟨456, true, (49003/250000)⟩, ⟨145, true, (202611/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 4, 9, 13, 19, 54, 55, 58, 59] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 55, [8, 4, 7], ⟨146, true, (394331/1000000)⟩⟩, ⟨.polynomial 57, [4, 3, 8], ⟨156, true, (397391/1000000)⟩⟩, ⟨.polynomial 63, [8], ⟨134, false, (797389/1000000)⟩⟩, ⟨.polynomial 64, [3], ⟨345, false, (419547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 3,1, true⟩, [0, 9, 13, 14, 5, 4], ⟨136, true, (144649/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 4,5, true⟩, [1, 10, 14, 15, 1], ⟨456, false, (233547/1000000)⟩⟩]
def state62 : List Endpoint := [⟨456, false, (233547/1000000)⟩, ⟨136, true, (144649/500000)⟩, ⟨345, false, (419547/1000000)⟩, ⟨134, false, (797389/1000000)⟩, ⟨156, true, (397391/1000000)⟩, ⟨146, true, (394331/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨134, false, (797389/1000000)⟩, ⟨146, true, (394331/1000000)⟩, ⟨136, true, (144649/500000)⟩, ⟨346, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨456, false, (233547/1000000)⟩, ⟨156, true, (397391/1000000)⟩]
def zeroTest : BaryTest := ⟨(3,4,1),6,5,6,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-608515137/398694500000) := by decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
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
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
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
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate62 (⟨134, false, (797389/1000000)⟩) (by decide +kernel), hstate62 (⟨146, true, (394331/1000000)⟩) (by decide +kernel), hstate62 (⟨136, true, (144649/500000)⟩) (by decide +kernel), hstate62 (⟨346, true, (93/1000)⟩) (by decide +kernel), hstate62 (⟨356, true, (93/1000)⟩) (by decide +kernel), hstate62 (⟨456, false, (233547/1000000)⟩) (by decide +kernel), hstate62 (⟨156, true, (397391/1000000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmpmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmpmpm
