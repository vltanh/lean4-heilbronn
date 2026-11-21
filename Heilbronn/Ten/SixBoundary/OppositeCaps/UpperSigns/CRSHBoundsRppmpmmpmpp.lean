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

/-! The scalar contradiction of the CR/SH route BoundsRppmpmmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmpp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (6,8,5) true, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) false, Bracket.fact (2,7,9) true, Bracket.fact (3,5,6) true] ++ base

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
  let tb18 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨169, false, (112461188829/200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (166001407571509/251000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨249, true, (569776493/1575025000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (1127037373/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (112461188829/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((112461188829/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (569776493/1575025000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-569776493/1575025000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpmp.Stage0.terminalBox 2 4 5 false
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
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 5 6 9
def clause : Clause := [[(-1,[356, 249]), (1,[569, 234]), (-1,[369, 245]), (-1,[359, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 8 9 0 2 4 6
def clause : Clause := [[(-1,[24, 689]), (-1,[246, 89]), (1,[46, 289]), (-1,[26, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (1,[257, 89]), (-1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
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
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 77, 84, 79, 20], ⟨13, true, (114609/1000000)⟩⟩, ⟨.polynomial 1, [88, 56, 0, 68, 20], ⟨123, true, (116803/1000000)⟩⟩, ⟨.polynomial 2, [58, 49, 54, 53, 7], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 3, [54, 46, 53, 49, 6], ⟨136, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [88, 55, 81, 2, 12], ⟨13, true, (117543/1000000)⟩⟩, ⟨.polynomial 5, [60, 35, 51, 45, 9], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 6, [61, 31, 53, 40, 7], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [88, 48, 75, 73, 13], ⟨38, true, (4231/40000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨13, true, (117543/1000000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨123, true, (116803/1000000)⟩, ⟨13, true, (114609/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 31, 76, 34, 22], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [70, 37, 66, 46, 16], ⟨489, true, (109611/1000000)⟩⟩, ⟨.polynomial 10, [90, 33, 81, 67, 23], ⟨129, true, (4231/40000)⟩⟩, ⟨.polynomial 11, [85, 1, 79, 47, 28], ⟨589, true, (4609/40000)⟩⟩, ⟨.polynomial 12, [70, 53, 69, 54, 22], ⟨789, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [55, 98, 71, 92, 78, 89, 28], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 14, [48, 89, 39, 92, 47, 90, 30], ⟨478, true, (57101/500000)⟩⟩, ⟨.polynomial 15, [41, 101, 85, 78, 87, 77, 24], ⟨16, true, (13943/100000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (13943/100000)⟩, ⟨478, true, (57101/500000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨589, true, (4609/40000)⟩, ⟨129, true, (4231/40000)⟩, ⟨489, true, (109611/1000000)⟩, ⟨689, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [66, 76, 59, 80, 64, 78, 28], ⟨569, true, (114761/1000000)⟩⟩, ⟨.polynomial 17, [95, 10, 55, 12, 93, 72, 21], ⟨47, true, (109919/1000000)⟩⟩, ⟨.polynomial 18, [82, 14, 57, 16, 80, 69, 23], ⟨256, true, (109841/1000000)⟩⟩, ⟨.polynomial 19, [98, 46, 96, 64, 14, 48, 23], ⟨67, true, (1979/20000)⟩⟩, ⟨.polynomial 20, [87, 47, 83, 65, 18, 52, 25], ⟨267, true, (12359/125000)⟩⟩, ⟨.polynomial 21, [107, 12, 83, 89, 104, 11, 27], ⟨46, true, (21837/200000)⟩⟩, ⟨.polynomial 22, [107, 9, 98, 79, 104, 10, 35], ⟨257, true, (109781/1000000)⟩⟩, ⟨.polynomial 23, [7, 93, 49], ⟨18, true, (32543/100000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (32543/100000)⟩, ⟨257, true, (109781/1000000)⟩, ⟨46, true, (21837/200000)⟩, ⟨267, true, (12359/125000)⟩, ⟨67, true, (1979/20000)⟩, ⟨256, true, (109841/1000000)⟩, ⟨47, true, (109919/1000000)⟩, ⟨569, true, (114761/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [4, 94, 46], ⟨78, true, (5699/20000)⟩⟩, ⟨.polynomial 25, [5, 94, 46], ⟨69, true, (5699/20000)⟩⟩, ⟨.polynomial 26, [12, 84, 68], ⟨239, true, (32543/100000)⟩⟩, ⟨.polynomial 27, [6, 86, 49], ⟨278, true, (35609/125000)⟩⟩, ⟨.polynomial 28, [7, 86, 49], ⟨269, true, (35609/125000)⟩⟩, ⟨.polynomial 29, [79, 72, 12], ⟨359, true, (300761/1000000)⟩⟩, ⟨.polynomial 30, [26, 74, 56], ⟨138, true, (306173/1000000)⟩⟩, ⟨.polynomial 31, [24, 73, 55], ⟨139, true, (306173/1000000)⟩⟩]
def state3 : List Endpoint := [⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (300761/1000000)⟩, ⟨269, true, (35609/125000)⟩, ⟨278, true, (35609/125000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (5699/20000)⟩, ⟨78, true, (5699/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [76, 75, 23], ⟨389, true, (306173/1000000)⟩⟩, ⟨.polynomial 33, [67, 18, 58], ⟨148, true, (150101/500000)⟩⟩, ⟨.polynomial 34, [59, 58, 21], ⟨189, true, (306173/1000000)⟩⟩, ⟨.polynomial 35, [102], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 36, [113], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 37, [92], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 38, [89], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 73, 112, 21, 113, 75, 69], ⟨579, true, (28993/250000)⟩⟩]
def state4 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨148, true, (150101/500000)⟩, ⟨389, true, (306173/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨579, true, (28993/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨189, true, (306173/1000000)⟩, ⟨148, true, (150101/500000)⟩, ⟨389, true, (306173/1000000)⟩, ⟨139, true, (306173/1000000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨359, true, (300761/1000000)⟩, ⟨269, true, (35609/125000)⟩, ⟨278, true, (35609/125000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (5699/20000)⟩, ⟨78, true, (5699/20000)⟩, ⟨18, true, (32543/100000)⟩, ⟨257, true, (109781/1000000)⟩, ⟨46, true, (21837/200000)⟩, ⟨67, true, (1979/20000)⟩, ⟨256, true, (109841/1000000)⟩, ⟨16, true, (13943/100000)⟩, ⟨789, true, (120173/1000000)⟩, ⟨129, true, (4231/40000)⟩, ⟨38, true, (4231/40000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨136, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨169, false, (112461188829/200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 27, 29, 32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 58, 61, 62, 64, 65, 66, 67, 70, 71, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 106, 108, 109, 110, 111, 113, 116, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 52, 83, 84, 18, 57, 54], ⟨467, true, (12149/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [43, 1, 81, 85, 90, 21, 12], ⟨267, true, (12241/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [43, 51, 83, 23, 84, 42], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [44, 52, 84, 24, 90, 26, 38], ⟨269, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [45, 53, 85, 25, 89, 62, 60], ⟨456, true, (106731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [46, 54, 86, 26, 84, 10], ⟨689, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 51, 86, 25, 91, 1, 61], ⟨457, true, (106537/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [47, 1, 21, 88, 100, 85, 20], ⟨236, true, (117661/1000000)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (117661/1000000)⟩, ⟨457, true, (106537/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨269, false, (158613/250000)⟩, ⟨69, false, (1297/2000)⟩, ⟨267, true, (12241/100000)⟩, ⟨467, true, (12149/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [48, 30, 88, 23, 101, 86, 21], ⟨237, true, (168563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 77, 84, 1, 26, 72, 2], ⟨567, true, (4103/31250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [48, 74, 30, 2, 84, 76, 66], ⟨468, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [48, 70, 83, 2, 99, 35, 51], ⟨78, false, (158613/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [49, 71, 84, 3, 83, 19], ⟨789, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 58, 85, 11, 90, 8, 68], ⟨457, true, (106837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [49, 1, 86, 26, 104, 30, 96], ⟨17, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [49, 69, 42, 83, 25, 70, 66], ⟨569, true, (159133/1000000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (159133/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (4103/31250)⟩, ⟨237, true, (168563/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [50, 69, 41, 83, 109, 108, 106], ⟨27, true, (13021/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [51, 70, 42, 84, 87, 50], ⟨357, false, (161597/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 70, 43, 81, 84, 74, 24], ⟨478, true, (31791/200000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [1, 9, 81, 83, 112, 110, 2], ⟨26, true, (53163/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [52, 4, 80, 84, 85, 28], ⟨136, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [53, 5, 81, 85, 55, 79, 47], ⟨146, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 5,1, true⟩, [54, 6, 82, 86, 55, 73], ⟨156, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [54, 69, 84, 85, 26, 8, 39], ⟨16, true, (45493/250000)⟩⟩]
def state7 : List Endpoint := [⟨16, true, (45493/250000)⟩, ⟨156, false, (1297/2000)⟩, ⟨146, false, (315391/500000)⟩, ⟨136, true, (123529/1000000)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (31791/200000)⟩, ⟨357, false, (161597/250000)⟩, ⟨27, true, (13021/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨16, true, (45493/250000)⟩, ⟨156, false, (1297/2000)⟩, ⟨146, false, (315391/500000)⟩, ⟨136, true, (123529/1000000)⟩, ⟨26, true, (53163/500000)⟩, ⟨478, true, (31791/200000)⟩, ⟨569, true, (159133/1000000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨789, true, (123529/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨468, true, (28993/250000)⟩, ⟨567, true, (4103/31250)⟩, ⟨236, true, (117661/1000000)⟩, ⟨689, true, (123529/1000000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨467, true, (12149/100000)⟩, ⟨579, true, (28993/250000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨138, true, (306173/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨149, true, (2259/20000)⟩, ⟨358, true, (2259/20000)⟩, ⟨169, false, (112461188829/200000000000)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (107207/200000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 23, 24, 25, 26, 27, 28, 33, 37, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [2, 47, 16, 50, 82, 80, 4], ⟨27, true, (53487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [28, 46, 6, 51, 64, 31, 26], ⟨357, false, (315391/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [29, 47, 7, 52, 64, 24], ⟨137, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [29, 45, 47, 50, 24, 16, 26], ⟨237, true, (178707/1000000)⟩⟩, ⟨.polynomial 39, [79, 11, 53], ⟨15, true, (303661/1000000)⟩⟩, ⟨.polynomial 40, [80, 77, 22], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 41, [6, 79, 52], ⟨18, true, (91993/250000)⟩⟩, ⟨.polynomial 42, [20, 74, 68], ⟨234, true, (303661/1000000)⟩⟩]
def state8 : List Endpoint := [⟨234, true, (303661/1000000)⟩, ⟨18, true, (91993/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨15, true, (303661/1000000)⟩, ⟨237, true, (178707/1000000)⟩, ⟨137, true, (123529/1000000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [4, 73, 62], ⟨239, true, (364707/1000000)⟩⟩, ⟨.polynomial 44, [76, 75, 20], ⟨248, true, (75493/250000)⟩⟩, ⟨.polynomial 45, [71, 67, 26], ⟨347, true, (30749/100000)⟩⟩, ⟨.polynomial 46, [69, 68, 23], ⟨357, true, (19831/62500)⟩⟩, ⟨.polynomial 47, [70, 67, 18], ⟨359, true, (345133/1000000)⟩⟩, ⟨.polynomial 48, [16, 69, 59], ⟨138, true, (309529/1000000)⟩⟩, ⟨.polynomial 49, [11, 68, 58], ⟨139, true, (309529/1000000)⟩⟩, ⟨.polynomial 50, [71, 70, 29], ⟨389, true, (309529/1000000)⟩⟩]
def state9 : List Endpoint := [⟨389, true, (309529/1000000)⟩, ⟨139, true, (309529/1000000)⟩, ⟨138, true, (309529/1000000)⟩, ⟨359, true, (345133/1000000)⟩, ⟨357, true, (19831/62500)⟩, ⟨347, true, (30749/100000)⟩, ⟨248, true, (75493/250000)⟩, ⟨239, true, (364707/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [66, 32, 63], ⟨146, true, (30749/100000)⟩⟩, ⟨.polynomial 52, [67, 22, 62], ⟨148, true, (68991/200000)⟩⟩, ⟨.polynomial 53, [67, 30, 65], ⟨156, true, (19831/62500)⟩⟩, ⟨.polynomial 54, [64, 63, 28], ⟨189, true, (309529/1000000)⟩⟩, ⟨.polynomial 2, [83, 6, 80, 79, 51], ⟨358, true, (29313/250000)⟩⟩, ⟨.polynomial 3, [80, 76, 79, 6, 50], ⟨136, true, (123943/1000000)⟩⟩, ⟨.polynomial 55, [74, 46, 73, 4, 41], ⟨489, true, (139167/1000000)⟩⟩, ⟨.polynomial 56, [2, 74, 10, 75, 41], ⟨589, true, (8783/62500)⟩⟩]
def state10 : List Endpoint := [⟨589, true, (8783/62500)⟩, ⟨489, true, (139167/1000000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨189, true, (309529/1000000)⟩, ⟨156, true, (19831/62500)⟩, ⟨148, true, (68991/200000)⟩, ⟨146, true, (30749/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [86, 72, 9, 77, 54], ⟨149, true, (29313/250000)⟩⟩, ⟨.polynomial 6, [87, 70, 11, 75, 52], ⟨137, true, (123943/1000000)⟩⟩, ⟨.polynomial 7, [105, 10, 97, 96, 58], ⟨38, true, (27323/250000)⟩⟩, ⟨.polynomial 8, [100, 7, 98, 73, 65], ⟨689, true, (123943/1000000)⟩⟩, ⟨.polynomial 10, [106, 8, 102, 92, 65], ⟨129, true, (27323/250000)⟩⟩, ⟨.polynomial 12, [94, 13, 93, 83, 63], ⟨789, true, (123943/1000000)⟩⟩, ⟨.polynomial 17, [106, 4, 38, 50, 105, 92, 60], ⟨47, true, (66101/500000)⟩⟩, ⟨.polynomial 18, [100, 9, 46, 52, 98, 90, 62], ⟨256, true, (16521/125000)⟩⟩]
def state11 : List Endpoint := [⟨256, true, (16521/125000)⟩, ⟨47, true, (66101/500000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨689, true, (123943/1000000)⟩, ⟨38, true, (27323/250000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 19, [109, 79, 27, 89, 52, 44, 62], ⟨67, true, (16361/125000)⟩⟩, ⟨.polynomial 20, [25, 80, 101, 90, 54, 49, 64], ⟨267, true, (127767/1000000)⟩⟩, ⟨.polynomial 21, [116, 6, 101, 105, 38, 11, 66], ⟨46, true, (28797/250000)⟩⟩, ⟨.polynomial 22, [116, 5, 110, 99, 34, 11, 72], ⟨257, true, (115457/1000000)⟩⟩, ⟨.polynomial 24, [3, 109, 79], ⟨78, true, (39611/125000)⟩⟩, ⟨.polynomial 25, [4, 109, 79], ⟨69, true, (39611/125000)⟩⟩, ⟨.polynomial 57, [51, 6, 96], ⟨235, true, (342829/1000000)⟩⟩, ⟨.polynomial 27, [5, 105, 82], ⟨278, true, (313767/1000000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (313767/1000000)⟩, ⟨235, true, (342829/1000000)⟩, ⟨69, true, (39611/125000)⟩, ⟨78, true, (39611/125000)⟩, ⟨257, true, (115457/1000000)⟩, ⟨46, true, (28797/250000)⟩, ⟨267, true, (127767/1000000)⟩, ⟨67, true, (16361/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [6, 105, 82], ⟨269, true, (313767/1000000)⟩⟩, ⟨.polynomial 30, [19, 97, 87], ⟨138, true, (309943/1000000)⟩⟩, ⟨.polynomial 31, [16, 96, 86], ⟨139, true, (309943/1000000)⟩⟩, ⟨.polynomial 32, [99, 98, 15], ⟨389, true, (309943/1000000)⟩⟩, ⟨.polynomial 34, [89, 88, 14], ⟨189, true, (309943/1000000)⟩⟩, ⟨.polynomial 35, [37], ⟨123, true, (303661/1000000)⟩⟩, ⟨.polynomial 36, [41], ⟨13, true, (303661/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [88, 97, 54, 16, 41, 98, 95], ⟨579, true, (118809/1000000)⟩⟩]
def state13 : List Endpoint := [⟨579, true, (118809/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨269, true, (313767/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨579, true, (118809/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨189, true, (309943/1000000)⟩, ⟨389, true, (309943/1000000)⟩, ⟨139, true, (309943/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨269, true, (313767/1000000)⟩, ⟨278, true, (313767/1000000)⟩, ⟨235, true, (342829/1000000)⟩, ⟨69, true, (39611/125000)⟩, ⟨78, true, (39611/125000)⟩, ⟨257, true, (115457/1000000)⟩, ⟨46, true, (28797/250000)⟩, ⟨67, true, (16361/125000)⟩, ⟨256, true, (16521/125000)⟩, ⟨47, true, (66101/500000)⟩, ⟨789, true, (123943/1000000)⟩, ⟨129, true, (27323/250000)⟩, ⟨38, true, (27323/250000)⟩, ⟨137, true, (123943/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨136, true, (123943/1000000)⟩, ⟨358, true, (29313/250000)⟩, ⟨156, true, (19831/62500)⟩, ⟨148, true, (68991/200000)⟩, ⟨146, true, (30749/100000)⟩, ⟨359, true, (345133/1000000)⟩, ⟨357, true, (19831/62500)⟩, ⟨347, true, (30749/100000)⟩, ⟨248, true, (75493/250000)⟩, ⟨239, true, (364707/1000000)⟩, ⟨18, true, (91993/250000)⟩, ⟨357, false, (315391/500000)⟩, ⟨27, true, (53487/500000)⟩, ⟨16, true, (45493/250000)⟩, ⟨156, false, (1297/2000)⟩, ⟨26, true, (53163/500000)⟩, ⟨17, true, (117661/1000000)⟩, ⟨457, true, (106837/1000000)⟩, ⟨78, false, (158613/250000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 26, 27, 29, 30, 31, 35, 36, 37, 38, 39, 41, 46, 47, 48, 49, 52, 55, 56, 58, 63, 66, 67, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 65, 38, 90, 13, 41, 26], ⟨467, true, (136211/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [57, 1, 88, 91, 38, 16, 8], ⟨267, true, (69599/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [57, 64, 90, 37, 94, 20, 51], ⟨269, false, (317009/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [58, 65, 91, 38, 89, 6], ⟨689, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [44, 63, 92, 18, 95, 43, 72], ⟨456, true, (106853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 1, 15, 93, 102, 90, 36], ⟨236, true, (121829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 23, 93, 17, 103, 91, 37], ⟨237, true, (191233/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [60, 84, 90, 1, 19, 35, 46], ⟨567, true, (137707/1000000)⟩⟩]
def state14 : List Endpoint := [⟨567, true, (137707/1000000)⟩, ⟨237, true, (191233/1000000)⟩, ⟨236, true, (121829/1000000)⟩, ⟨456, true, (106853/1000000)⟩, ⟨689, true, (61997/500000)⟩, ⟨269, false, (317009/500000)⟩, ⟨267, true, (69599/500000)⟩, ⟨467, true, (136211/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 4,8, true⟩, [60, 82, 23, 2, 38, 84, 76], ⟨468, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 0,8, true⟩, [60, 79, 90, 2, 102, 28, 63], ⟨78, false, (317009/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [61, 80, 91, 3, 90, 14], ⟨789, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [61, 2, 93, 94, 45, 27, 22], ⟨67, true, (35027/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 70, 93, 10, 96, 7, 79], ⟨457, true, (6679/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [62, 2, 94, 21, 107, 45, 102], ⟨17, true, (4887/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [62, 40, 36, 91, 41, 81, 78], ⟨569, true, (45363/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 81, 35, 44, 42, 82, 79], ⟨579, true, (14969/125000)⟩⟩]
def state15 : List Endpoint := [⟨579, true, (14969/125000)⟩, ⟨569, true, (45363/250000)⟩, ⟨17, true, (4887/40000)⟩, ⟨457, true, (6679/62500)⟩, ⟨67, true, (35027/250000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨468, true, (118809/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [63, 40, 38, 90, 92, 84, 41], ⟨468, true, (119733/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 82, 37, 45, 93, 85, 42], ⟨478, true, (184209/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [51, 10, 91, 92, 115, 113, 52], ⟨26, true, (107069/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [65, 4, 90, 93, 94, 24], ⟨136, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [66, 5, 91, 94, 68, 89, 41], ⟨146, false, (630251/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [66, 80, 93, 94, 22, 7, 53], ⟨16, true, (98311/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 85, 21, 88, 118, 116, 3], ⟨27, true, (21419/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [67, 84, 5, 89, 102, 70, 46], ⟨357, false, (630251/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (98311/500000)⟩, ⟨146, false, (630251/1000000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨478, true, (184209/1000000)⟩, ⟨468, true, (119733/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨16, true, (98311/500000)⟩, ⟨136, true, (61997/500000)⟩, ⟨26, true, (107069/1000000)⟩, ⟨478, true, (184209/1000000)⟩, ⟨468, true, (119733/1000000)⟩, ⟨579, true, (14969/125000)⟩, ⟨569, true, (45363/250000)⟩, ⟨17, true, (4887/40000)⟩, ⟨457, true, (6679/62500)⟩, ⟨67, true, (35027/250000)⟩, ⟨789, true, (61997/500000)⟩, ⟨78, false, (317009/500000)⟩, ⟨567, true, (137707/1000000)⟩, ⟨236, true, (121829/1000000)⟩, ⟨456, true, (106853/1000000)⟩, ⟨689, true, (61997/500000)⟩, ⟨267, true, (69599/500000)⟩, ⟨467, true, (136211/1000000)⟩, ⟨13, true, (303661/1000000)⟩, ⟨123, true, (303661/1000000)⟩, ⟨138, true, (309943/1000000)⟩, ⟨235, true, (342829/1000000)⟩, ⟨149, true, (29313/250000)⟩, ⟨156, false, (1297/2000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨239, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23, 25, 26, 30, 33, 45, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [28, 44, 5, 49, 61, 22], ⟨137, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [26, 47, 15, 49, 24, 22, 16], ⟨237, true, (192133/1000000)⟩⟩, ⟨.polynomial 39, [75, 11, 50], ⟨15, true, (12327/40000)⟩⟩, ⟨.polynomial 41, [5, 74, 48], ⟨18, true, (191311/500000)⟩⟩, ⟨.polynomial 58, [15, 74, 45], ⟨69, true, (81527/250000)⟩⟩, ⟨.polynomial 59, [16, 76, 47], ⟨78, true, (81527/250000)⟩⟩, ⟨.polynomial 42, [21, 72, 66], ⟨234, true, (307829/1000000)⟩⟩, ⟨.polynomial 43, [5, 71, 60], ⟨239, true, (378133/1000000)⟩⟩]
def state17 : List Endpoint := [⟨239, true, (378133/1000000)⟩, ⟨234, true, (307829/1000000)⟩, ⟨78, true, (81527/250000)⟩, ⟨69, true, (81527/250000)⟩, ⟨18, true, (191311/500000)⟩, ⟨15, true, (12327/40000)⟩, ⟨237, true, (192133/1000000)⟩, ⟨137, true, (61997/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 60, [26, 72, 49], ⟨269, true, (162599/500000)⟩⟩, ⟨.polynomial 61, [27, 74, 51], ⟨278, true, (162599/500000)⟩⟩, ⟨.polynomial 45, [70, 66, 29], ⟨347, true, (322211/1000000)⟩⟩, ⟨.polynomial 46, [68, 67, 25], ⟨357, true, (323707/1000000)⟩⟩, ⟨.polynomial 47, [69, 66, 20], ⟨359, true, (91863/250000)⟩⟩, ⟨.polynomial 48, [16, 68, 58], ⟨138, true, (154997/500000)⟩⟩, ⟨.polynomial 49, [13, 67, 57], ⟨139, true, (154997/500000)⟩⟩, ⟨.polynomial 50, [70, 69, 32], ⟨389, true, (154997/500000)⟩⟩]
def state18 : List Endpoint := [⟨389, true, (154997/500000)⟩, ⟨139, true, (154997/500000)⟩, ⟨138, true, (154997/500000)⟩, ⟨359, true, (91863/250000)⟩, ⟨357, true, (323707/1000000)⟩, ⟨347, true, (322211/1000000)⟩, ⟨278, true, (162599/500000)⟩, ⟨269, true, (162599/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [65, 35, 62], ⟨146, true, (322211/1000000)⟩⟩, ⟨.polynomial 52, [66, 22, 61], ⟨148, true, (370209/1000000)⟩⟩, ⟨.polynomial 53, [66, 32, 64], ⟨156, true, (323707/1000000)⟩⟩, ⟨.polynomial 54, [63, 62, 31], ⟨189, true, (154997/500000)⟩⟩, ⟨.polynomial 2, [82, 6, 79, 78, 52], ⟨358, true, (117317/1000000)⟩⟩, ⟨.polynomial 3, [79, 75, 78, 6, 51], ⟨136, true, (124001/1000000)⟩⟩, ⟨.polynomial 55, [73, 46, 72, 4, 49], ⟨489, true, (148149/1000000)⟩⟩, ⟨.polynomial 56, [2, 73, 10, 74, 49], ⟨589, true, (147331/1000000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (147331/1000000)⟩, ⟨489, true, (148149/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨189, true, (154997/500000)⟩, ⟨156, true, (323707/1000000)⟩, ⟨148, true, (370209/1000000)⟩, ⟨146, true, (322211/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 5, [85, 71, 9, 76, 55], ⟨149, true, (117317/1000000)⟩⟩, ⟨.polynomial 6, [86, 69, 11, 74, 53], ⟨137, true, (124001/1000000)⟩⟩, ⟨.polynomial 8, [97, 6, 95, 71, 64], ⟨689, true, (124001/1000000)⟩⟩, ⟨.polynomial 10, [102, 7, 99, 90, 64], ⟨129, true, (21869/200000)⟩⟩, ⟨.polynomial 12, [92, 12, 91, 81, 63], ⟨789, true, (124001/1000000)⟩⟩, ⟨.polynomial 17, [103, 3, 39, 49, 102, 90, 60], ⟨47, true, (135229/1000000)⟩⟩, ⟨.polynomial 18, [97, 8, 46, 51, 96, 88, 62], ⟨256, true, (5409/40000)⟩⟩, ⟨.polynomial 21, [109, 4, 97, 100, 35, 8, 64], ⟨46, true, (58207/500000)⟩⟩]
def state20 : List Endpoint := [⟨46, true, (58207/500000)⟩, ⟨256, true, (5409/40000)⟩, ⟨47, true, (135229/1000000)⟩, ⟨789, true, (124001/1000000)⟩, ⟨129, true, (21869/200000)⟩, ⟨689, true, (124001/1000000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [109, 3, 105, 95, 33, 8, 69], ⟨257, true, (116319/1000000)⟩⟩, ⟨.polynomial 30, [11, 88, 78], ⟨138, true, (310001/1000000)⟩⟩, ⟨.polynomial 31, [8, 87, 77], ⟨139, true, (310001/1000000)⟩⟩, ⟨.polynomial 32, [90, 89, 8], ⟨389, true, (310001/1000000)⟩⟩, ⟨.polynomial 34, [80, 79, 7], ⟨189, true, (310001/1000000)⟩⟩, ⟨.polynomial 35, [30], ⟨123, true, (307829/1000000)⟩⟩, ⟨.polynomial 36, [35], ⟨13, true, (12327/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 87, 48, 112, 7, 55, 22], ⟨467, true, (69273/500000)⟩⟩]
def state21 : List Endpoint := [⟨467, true, (69273/500000)⟩, ⟨13, true, (12327/40000)⟩, ⟨123, true, (307829/1000000)⟩, ⟨189, true, (310001/1000000)⟩, ⟨389, true, (310001/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨257, true, (116319/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [79, 47, 110, 113, 44, 9, 31], ⟨267, true, (141773/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,9, false⟩, [79, 86, 112, 43, 116, 13, 74], ⟨269, false, (634011/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [80, 87, 113, 44, 111, 5], ⟨689, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [56, 85, 114, 54, 117, 53, 94], ⟨456, true, (53433/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [81, 1, 39, 115, 123, 112, 36], ⟨236, true, (123253/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [82, 16, 115, 39, 124, 113, 37], ⟨237, true, (99543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [82, 106, 112, 1, 13, 34, 56], ⟨567, true, (138751/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 7, 8,9, false⟩, [82, 100, 111, 1, 110, 11], ⟨789, true, (62001/500000)⟩⟩]
def state22 : List Endpoint := [⟨789, true, (62001/500000)⟩, ⟨567, true, (138751/1000000)⟩, ⟨237, true, (99543/500000)⟩, ⟨236, true, (123253/1000000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (141773/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨789, true, (62001/500000)⟩, ⟨567, true, (138751/1000000)⟩, ⟨237, true, (99543/500000)⟩, ⟨236, true, (123253/1000000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨269, false, (634011/1000000)⟩, ⟨267, true, (141773/1000000)⟩, ⟨467, true, (69273/500000)⟩, ⟨13, true, (12327/40000)⟩, ⟨123, true, (307829/1000000)⟩, ⟨139, true, (310001/1000000)⟩, ⟨138, true, (310001/1000000)⟩, ⟨47, true, (135229/1000000)⟩, ⟨137, true, (124001/1000000)⟩, ⟨149, true, (117317/1000000)⟩, ⟨136, true, (124001/1000000)⟩, ⟨358, true, (117317/1000000)⟩, ⟨156, true, (323707/1000000)⟩, ⟨148, true, (370209/1000000)⟩, ⟨146, true, (322211/1000000)⟩, ⟨359, true, (91863/250000)⟩, ⟨357, true, (323707/1000000)⟩, ⟨347, true, (322211/1000000)⟩, ⟨278, true, (162599/500000)⟩, ⟨78, true, (81527/250000)⟩, ⟨18, true, (191311/500000)⟩, ⟨357, false, (630251/1000000)⟩, ⟨27, true, (21419/200000)⟩, ⟨468, true, (119733/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨148, false, (189/251)⟩, ⟨378, false, (106752735207/200000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 18, 22, 23, 26, 27, 29, 30, 31, 35, 36, 37, 38, 42, 44, 48, 49, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 29, 67, 68, 28, 13, 25], ⟨67, true, (887/6250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 44, 67, 8, 70, 5, 53], ⟨457, true, (53433/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [39, 2, 68, 26, 79, 28, 76], ⟨17, true, (12373/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [39, 23, 19, 65, 24, 55, 52], ⟨569, true, (48473/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 55, 18, 27, 25, 56, 53], ⟨579, true, (3053/25000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [40, 23, 21, 64, 66, 58, 24], ⟨468, true, (122413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [41, 56, 20, 28, 67, 59, 25], ⟨478, true, (97689/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [34, 8, 65, 66, 87, 85, 35], ⟨26, true, (107099/1000000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (107099/1000000)⟩, ⟨478, true, (97689/500000)⟩, ⟨468, true, (122413/1000000)⟩, ⟨579, true, (3053/25000)⟩, ⟨569, true, (48473/250000)⟩, ⟨17, true, (12373/100000)⟩, ⟨457, true, (53433/500000)⟩, ⟨67, true, (887/6250)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [42, 4, 64, 67, 68, 19], ⟨136, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 4,1, true⟩, [43, 5, 65, 68, 45, 63, 24], ⟨146, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [43, 54, 67, 68, 19, 7, 36], ⟨16, true, (100487/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [1, 59, 19, 62, 90, 88, 3], ⟨27, true, (1071/10000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,5, true⟩, [44, 58, 5, 63, 76, 47, 29], ⟨357, false, (630243/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,1, true⟩, [45, 59, 6, 64, 76, 25], ⟨137, true, (62001/500000)⟩⟩, ⟨.polynomial 39, [89, 11, 64], ⟨15, true, (30973/100000)⟩⟩, ⟨.polynomial 41, [4, 88, 62], ⟨18, true, (193487/500000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (193487/500000)⟩, ⟨15, true, (30973/100000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨16, true, (100487/500000)⟩, ⟨146, false, (630243/1000000)⟩, ⟨136, true, (62001/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 58, [15, 88, 59], ⟨69, true, (4099/12500)⟩⟩, ⟨.polynomial 59, [16, 90, 61], ⟨78, true, (4099/12500)⟩⟩, ⟨.polynomial 42, [21, 86, 80], ⟨234, true, (309253/1000000)⟩⟩, ⟨.polynomial 43, [21, 85, 74], ⟨239, true, (192543/500000)⟩⟩, ⟨.polynomial 60, [27, 86, 63], ⟨269, true, (327773/1000000)⟩⟩, ⟨.polynomial 61, [28, 88, 65], ⟨278, true, (327773/1000000)⟩⟩, ⟨.polynomial 45, [84, 80, 30], ⟨347, true, (162273/500000)⟩⟩, ⟨.polynomial 46, [82, 81, 24], ⟨357, true, (324751/1000000)⟩⟩]
def state25 : List Endpoint := [⟨357, true, (324751/1000000)⟩, ⟨347, true, (162273/500000)⟩, ⟨278, true, (327773/1000000)⟩, ⟨269, true, (327773/1000000)⟩, ⟨239, true, (192543/500000)⟩, ⟨234, true, (309253/1000000)⟩, ⟨78, true, (4099/12500)⟩, ⟨69, true, (4099/12500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 47, [83, 80, 20], ⟨359, true, (94973/250000)⟩⟩, ⟨.polynomial 48, [16, 82, 72], ⟨138, true, (155001/500000)⟩⟩, ⟨.polynomial 49, [12, 81, 71], ⟨139, true, (155001/500000)⟩⟩, ⟨.polynomial 51, [78, 35, 75], ⟨146, true, (162273/500000)⟩⟩, ⟨.polynomial 52, [79, 21, 74], ⟨148, true, (190689/500000)⟩⟩, ⟨.polynomial 53, [79, 30, 77], ⟨156, true, (324751/1000000)⟩⟩, ⟨.polynomial 2, [94, 4, 91, 90, 66], ⟨358, true, (58659/500000)⟩⟩, ⟨.polynomial 55, [84, 46, 83, 2, 62], ⟨489, true, (37891/250000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (37891/250000)⟩, ⟨358, true, (58659/500000)⟩, ⟨156, true, (324751/1000000)⟩, ⟨148, true, (190689/500000)⟩, ⟨146, true, (162273/500000)⟩, ⟨139, true, (155001/500000)⟩, ⟨138, true, (155001/500000)⟩, ⟨359, true, (94973/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨489, true, (37891/250000)⟩, ⟨358, true, (58659/500000)⟩, ⟨156, true, (324751/1000000)⟩, ⟨148, true, (190689/500000)⟩, ⟨146, true, (162273/500000)⟩, ⟨139, true, (155001/500000)⟩, ⟨359, true, (94973/250000)⟩, ⟨357, true, (324751/1000000)⟩, ⟨347, true, (162273/500000)⟩, ⟨278, true, (327773/1000000)⟩, ⟨269, true, (327773/1000000)⟩, ⟨239, true, (192543/500000)⟩, ⟨234, true, (309253/1000000)⟩, ⟨78, true, (4099/12500)⟩, ⟨69, true, (4099/12500)⟩, ⟨18, true, (193487/500000)⟩, ⟨15, true, (30973/100000)⟩, ⟨137, true, (62001/500000)⟩, ⟨357, false, (630243/1000000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨26, true, (107099/1000000)⟩, ⟨468, true, (122413/1000000)⟩, ⟨579, true, (3053/25000)⟩, ⟨17, true, (12373/100000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨13, true, (12327/40000)⟩, ⟨123, true, (307829/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 27, 29, 30, 32, 36, 37, 41, 42, 62, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 56, [1, 49, 6, 50, 31], ⟨589, true, (18889/125000)⟩⟩, ⟨.polynomial 5, [60, 47, 6, 52, 34], ⟨149, true, (58659/500000)⟩⟩, ⟨.polynomial 17, [73, 19, 27, 31, 72, 61, 35], ⟨47, true, (6789/50000)⟩⟩, ⟨.polynomial 18, [67, 23, 30, 33, 66, 59, 37], ⟨256, true, (67869/500000)⟩⟩, ⟨.polynomial 21, [78, 32, 67, 70, 25, 4, 39], ⟨46, true, (116837/1000000)⟩⟩, ⟨.polynomial 22, [78, 31, 75, 65, 24, 4, 43], ⟨257, true, (58391/500000)⟩⟩, ⟨.polynomial 35, [18], ⟨123, true, (309253/1000000)⟩⟩, ⟨.polynomial 36, [23], ⟨13, true, (30973/100000)⟩⟩]
def state27 : List Endpoint := [⟨13, true, (30973/100000)⟩, ⟨123, true, (309253/1000000)⟩, ⟨257, true, (58391/500000)⟩, ⟨46, true, (116837/1000000)⟩, ⟨256, true, (67869/500000)⟩, ⟨47, true, (6789/50000)⟩, ⟨149, true, (58659/500000)⟩, ⟨589, true, (18889/125000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [48, 55, 32, 78, 3, 35, 12], ⟨467, true, (2171/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [48, 32, 76, 79, 30, 5, 19], ⟨267, true, (14223/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [48, 38, 24, 78, 85, 75, 21], ⟨236, true, (123991/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [49, 37, 78, 24, 86, 76, 22], ⟨237, true, (202277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [49, 70, 75, 1, 6, 19, 37], ⟨567, true, (27793/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [49, 35, 75, 76, 32, 10, 26], ⟨67, true, (142257/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [49, 42, 24, 76, 86, 29, 83], ⟨16, true, (101467/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [50, 41, 76, 24, 87, 30, 84], ⟨17, true, (124191/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (124191/1000000)⟩, ⟨16, true, (101467/500000)⟩, ⟨67, true, (142257/1000000)⟩, ⟨567, true, (27793/200000)⟩, ⟨237, true, (202277/1000000)⟩, ⟨236, true, (123991/1000000)⟩, ⟨267, true, (14223/100000)⟩, ⟨467, true, (2171/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [50, 20, 36, 74, 22, 65, 62], ⟨569, true, (199229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [51, 65, 34, 25, 23, 66, 63], ⟨579, true, (1543/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [51, 20, 38, 73, 75, 68, 21], ⟨468, true, (61799/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 66, 36, 26, 76, 69, 22], ⟨478, true, (199847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [38, 7, 74, 75, 95, 93, 39], ⟨26, true, (1071/10000)⟩⟩, ⟨.polynomial 39, [91, 5, 68], ⟨15, true, (310191/1000000)⟩⟩, ⟨.polynomial 41, [7, 90, 66], ⟨18, true, (194467/500000)⟩⟩, ⟨.polynomial 58, [9, 90, 64], ⟨69, true, (328257/1000000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (328257/1000000)⟩, ⟨18, true, (194467/500000)⟩, ⟨15, true, (310191/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨478, true, (199847/1000000)⟩, ⟨468, true, (61799/500000)⟩, ⟨579, true, (1543/12500)⟩, ⟨569, true, (199229/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [10, 92, 66], ⟨78, true, (328257/1000000)⟩⟩, ⟨.polynomial 42, [14, 88, 83], ⟨234, true, (309991/1000000)⟩⟩, ⟨.polynomial 43, [14, 87, 78], ⟨239, true, (388277/1000000)⟩⟩, ⟨.polynomial 60, [17, 88, 68], ⟨269, true, (32823/100000)⟩⟩, ⟨.polynomial 61, [18, 90, 70], ⟨278, true, (32823/100000)⟩⟩, ⟨.polynomial 45, [87, 83, 20], ⟨347, true, (20309/62500)⟩⟩, ⟨.polynomial 46, [85, 84, 17], ⟨357, true, (64993/200000)⟩⟩, ⟨.polynomial 47, [86, 84, 14], ⟨359, true, (385229/1000000)⟩⟩]
def state30 : List Endpoint := [⟨359, true, (385229/1000000)⟩, ⟨357, true, (64993/200000)⟩, ⟨347, true, (20309/62500)⟩, ⟨278, true, (32823/100000)⟩, ⟨269, true, (32823/100000)⟩, ⟨239, true, (388277/1000000)⟩, ⟨234, true, (309991/1000000)⟩, ⟨78, true, (328257/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨359, true, (385229/1000000)⟩, ⟨357, true, (64993/200000)⟩, ⟨347, true, (20309/62500)⟩, ⟨278, true, (32823/100000)⟩, ⟨269, true, (32823/100000)⟩, ⟨239, true, (388277/1000000)⟩, ⟨234, true, (309991/1000000)⟩, ⟨78, true, (328257/1000000)⟩, ⟨69, true, (328257/1000000)⟩, ⟨18, true, (194467/500000)⟩, ⟨15, true, (310191/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨478, true, (199847/1000000)⟩, ⟨468, true, (61799/500000)⟩, ⟨579, true, (1543/12500)⟩, ⟨17, true, (124191/1000000)⟩, ⟨567, true, (27793/200000)⟩, ⟨467, true, (2171/15625)⟩, ⟨13, true, (30973/100000)⟩, ⟨123, true, (309253/1000000)⟩, ⟨149, true, (58659/500000)⟩, ⟨358, true, (58659/500000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 23, 24, 25, 30, 33, 49, 51, 52, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 51, [46, 17, 43], ⟨146, true, (20309/62500)⟩⟩, ⟨.polynomial 52, [47, 13, 42], ⟨148, true, (385847/1000000)⟩⟩, ⟨.polynomial 53, [47, 18, 45], ⟨156, true, (64993/200000)⟩⟩, ⟨.polynomial 55, [51, 23, 50, 1, 33], ⟨489, true, (76461/500000)⟩⟩, ⟨.polynomial 56, [25, 51, 4, 52, 33], ⟨589, true, (76367/500000)⟩⟩, ⟨.polynomial 17, [73, 27, 30, 23, 72, 61, 36], ⟨47, true, (13597/100000)⟩⟩, ⟨.polynomial 18, [67, 30, 33, 25, 66, 59, 38], ⟨256, true, (135911/1000000)⟩⟩, ⟨.polynomial 21, [78, 35, 67, 70, 18, 3, 40], ⟨46, true, (117003/1000000)⟩⟩]
def state31 : List Endpoint := [⟨46, true, (117003/1000000)⟩, ⟨256, true, (135911/1000000)⟩, ⟨47, true, (13597/100000)⟩, ⟨589, true, (76367/500000)⟩, ⟨489, true, (76461/500000)⟩, ⟨156, true, (64993/200000)⟩, ⟨148, true, (385847/1000000)⟩, ⟨146, true, (20309/62500)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [78, 34, 75, 65, 31, 3, 44], ⟨257, true, (5849/50000)⟩⟩, ⟨.polynomial 35, [15], ⟨123, true, (309991/1000000)⟩⟩, ⟨.polynomial 36, [20], ⟨13, true, (310191/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 56, 26, 78, 3, 38, 10], ⟨467, true, (8689/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [49, 26, 76, 79, 23, 5, 16], ⟨267, true, (142319/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [49, 41, 21, 78, 85, 75, 18], ⟨236, true, (12433/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [50, 40, 78, 21, 86, 76, 19], ⟨237, true, (3181/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 70, 75, 1, 6, 16, 40], ⟨567, true, (139023/1000000)⟩⟩]
def state32 : List Endpoint := [⟨567, true, (139023/1000000)⟩, ⟨237, true, (3181/15625)⟩, ⟨236, true, (12433/100000)⟩, ⟨267, true, (142319/1000000)⟩, ⟨467, true, (8689/62500)⟩, ⟨13, true, (310191/1000000)⟩, ⟨123, true, (309991/1000000)⟩, ⟨257, true, (5849/50000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 29, 75, 76, 39, 10, 23], ⟨67, true, (142331/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 45, 21, 76, 86, 26, 83], ⟨16, true, (203821/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [51, 44, 76, 21, 87, 27, 84], ⟨17, true, (124399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [51, 18, 43, 74, 19, 66, 63], ⟨569, true, (100669/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [52, 66, 42, 22, 20, 67, 64], ⟨579, true, (62003/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [52, 18, 45, 73, 75, 69, 19], ⟨468, true, (15509/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 67, 44, 23, 76, 70, 20], ⟨478, true, (100787/500000)⟩⟩, ⟨.polynomial 39, [90, 4, 68], ⟨15, true, (310399/1000000)⟩⟩]
def state33 : List Endpoint := [⟨15, true, (310399/1000000)⟩, ⟨478, true, (100787/500000)⟩, ⟨468, true, (15509/125000)⟩, ⟨579, true, (62003/500000)⟩, ⟨569, true, (100669/500000)⟩, ⟨17, true, (124399/1000000)⟩, ⟨16, true, (203821/1000000)⟩, ⟨67, true, (142331/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 41, [6, 89, 66], ⟨18, true, (389821/1000000)⟩⟩, ⟨.polynomial 58, [8, 89, 64], ⟨69, true, (328331/1000000)⟩⟩, ⟨.polynomial 59, [9, 91, 66], ⟨78, true, (328331/1000000)⟩⟩, ⟨.polynomial 42, [13, 87, 82], ⟨234, true, (31033/100000)⟩⟩, ⟨.polynomial 43, [13, 86, 77], ⟨239, true, (24349/62500)⟩⟩, ⟨.polynomial 60, [16, 87, 68], ⟨269, true, (328319/1000000)⟩⟩, ⟨.polynomial 61, [17, 89, 70], ⟨278, true, (328319/1000000)⟩⟩, ⟨.polynomial 45, [86, 82, 19], ⟨347, true, (10157/31250)⟩⟩]
def state34 : List Endpoint := [⟨347, true, (10157/31250)⟩, ⟨278, true, (328319/1000000)⟩, ⟨269, true, (328319/1000000)⟩, ⟨239, true, (24349/62500)⟩, ⟨234, true, (31033/100000)⟩, ⟨78, true, (328331/1000000)⟩, ⟨69, true, (328331/1000000)⟩, ⟨18, true, (389821/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, true, (10157/31250)⟩, ⟨278, true, (328319/1000000)⟩, ⟨269, true, (328319/1000000)⟩, ⟨239, true, (24349/62500)⟩, ⟨234, true, (31033/100000)⟩, ⟨78, true, (328331/1000000)⟩, ⟨69, true, (328331/1000000)⟩, ⟨18, true, (389821/1000000)⟩, ⟨15, true, (310399/1000000)⟩, ⟨478, true, (100787/500000)⟩, ⟨468, true, (15509/125000)⟩, ⟨579, true, (62003/500000)⟩, ⟨569, true, (100669/500000)⟩, ⟨17, true, (124399/1000000)⟩, ⟨567, true, (139023/1000000)⟩, ⟨467, true, (8689/62500)⟩, ⟨13, true, (310191/1000000)⟩, ⟨123, true, (309991/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨149, true, (58659/500000)⟩, ⟨358, true, (58659/500000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 43, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 46, [51, 50, 14], ⟨357, true, (325023/1000000)⟩⟩, ⟨.polynomial 47, [52, 50, 13], ⟨359, true, (193669/500000)⟩⟩, ⟨.polynomial 51, [47, 17, 44], ⟨146, true, (10157/31250)⟩⟩, ⟨.polynomial 52, [48, 12, 43], ⟨148, true, (193787/500000)⟩⟩, ⟨.polynomial 53, [48, 18, 46], ⟨156, true, (325023/1000000)⟩⟩, ⟨.polynomial 55, [52, 24, 51, 1, 34], ⟨489, true, (153447/1000000)⟩⟩, ⟨.polynomial 56, [26, 52, 4, 53, 34], ⟨589, true, (1227/8000)⟩⟩, ⟨.polynomial 17, [74, 28, 31, 23, 73, 62, 37], ⟨47, true, (68013/500000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (68013/500000)⟩, ⟨589, true, (1227/8000)⟩, ⟨489, true, (153447/1000000)⟩, ⟨156, true, (325023/1000000)⟩, ⟨148, true, (193787/500000)⟩, ⟨146, true, (10157/31250)⟩, ⟨359, true, (193669/500000)⟩, ⟨357, true, (325023/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [68, 31, 34, 25, 67, 60, 39], ⟨256, true, (136001/1000000)⟩⟩, ⟨.polynomial 21, [79, 36, 68, 71, 27, 3, 41], ⟨46, true, (117067/1000000)⟩⟩, ⟨.polynomial 22, [79, 35, 76, 66, 32, 3, 45], ⟨257, true, (58529/500000)⟩⟩, ⟨.polynomial 35, [15], ⟨123, true, (31033/100000)⟩⟩, ⟨.polynomial 36, [20], ⟨13, true, (310399/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 57, 26, 79, 3, 39, 10], ⟨467, true, (34761/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [50, 25, 77, 80, 32, 5, 16], ⟨267, true, (17793/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 42, 21, 79, 86, 76, 18], ⟨236, true, (31117/250000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (31117/250000)⟩, ⟨267, true, (17793/125000)⟩, ⟨467, true, (34761/250000)⟩, ⟨13, true, (310399/1000000)⟩, ⟨123, true, (31033/100000)⟩, ⟨257, true, (58529/500000)⟩, ⟨46, true, (117067/1000000)⟩, ⟨256, true, (136001/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [51, 41, 79, 21, 87, 77, 19], ⟨237, true, (204099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 71, 76, 1, 6, 16, 41], ⟨567, true, (69521/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [51, 28, 76, 77, 40, 10, 23], ⟨67, true, (142349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [51, 46, 21, 77, 87, 26, 84], ⟨16, true, (204183/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [52, 45, 77, 21, 88, 27, 85], ⟨17, true, (62247/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [52, 18, 44, 75, 19, 67, 64], ⟨569, true, (202147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 67, 43, 22, 20, 68, 65], ⟨579, true, (12423/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [53, 18, 46, 74, 76, 70, 19], ⟨468, true, (24851/200000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (24851/200000)⟩, ⟨579, true, (12423/100000)⟩, ⟨569, true, (202147/1000000)⟩, ⟨17, true, (62247/500000)⟩, ⟨16, true, (204183/1000000)⟩, ⟨67, true, (142349/1000000)⟩, ⟨567, true, (69521/500000)⟩, ⟨237, true, (204099/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [54, 68, 45, 23, 77, 71, 20], ⟨478, true, (101117/500000)⟩⟩, ⟨.polynomial 39, [91, 4, 69], ⟨15, true, (155247/500000)⟩⟩, ⟨.polynomial 41, [6, 90, 67], ⟨18, true, (390183/1000000)⟩⟩, ⟨.polynomial 58, [8, 90, 65], ⟨69, true, (328349/1000000)⟩⟩, ⟨.polynomial 59, [9, 92, 67], ⟨78, true, (328349/1000000)⟩⟩, ⟨.polynomial 42, [13, 88, 83], ⟨234, true, (77617/250000)⟩⟩, ⟨.polynomial 43, [13, 87, 78], ⟨239, true, (390099/1000000)⟩⟩, ⟨.polynomial 60, [16, 88, 69], ⟨269, true, (41043/125000)⟩⟩]
def state38 : List Endpoint := [⟨269, true, (41043/125000)⟩, ⟨239, true, (390099/1000000)⟩, ⟨234, true, (77617/250000)⟩, ⟨78, true, (328349/1000000)⟩, ⟨69, true, (328349/1000000)⟩, ⟨18, true, (390183/1000000)⟩, ⟨15, true, (155247/500000)⟩, ⟨478, true, (101117/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨269, true, (41043/125000)⟩, ⟨239, true, (390099/1000000)⟩, ⟨234, true, (77617/250000)⟩, ⟨78, true, (328349/1000000)⟩, ⟨69, true, (328349/1000000)⟩, ⟨18, true, (390183/1000000)⟩, ⟨15, true, (155247/500000)⟩, ⟨478, true, (101117/500000)⟩, ⟨468, true, (24851/200000)⟩, ⟨579, true, (12423/100000)⟩, ⟨569, true, (202147/1000000)⟩, ⟨17, true, (62247/500000)⟩, ⟨567, true, (69521/500000)⟩, ⟨267, true, (17793/125000)⟩, ⟨467, true, (34761/250000)⟩, ⟨13, true, (310399/1000000)⟩, ⟨123, true, (31033/100000)⟩, ⟨26, true, (1071/10000)⟩, ⟨149, true, (58659/500000)⟩, ⟨358, true, (58659/500000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17, 18, 19, 20, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 61, [13, 57, 38], ⟨278, true, (41043/125000)⟩⟩, ⟨.polynomial 45, [54, 50, 15], ⟨347, true, (81261/250000)⟩⟩, ⟨.polynomial 46, [52, 51, 14], ⟨357, true, (162521/500000)⟩⟩, ⟨.polynomial 47, [53, 51, 13], ⟨359, true, (388147/1000000)⟩⟩, ⟨.polynomial 51, [48, 18, 45], ⟨146, true, (81261/250000)⟩⟩, ⟨.polynomial 52, [49, 12, 44], ⟨148, true, (194117/500000)⟩⟩, ⟨.polynomial 53, [49, 18, 47], ⟨156, true, (162521/500000)⟩⟩, ⟨.polynomial 55, [53, 25, 52, 1, 35], ⟨489, true, (9603/62500)⟩⟩]
def state39 : List Endpoint := [⟨489, true, (9603/62500)⟩, ⟨156, true, (162521/500000)⟩, ⟨148, true, (194117/500000)⟩, ⟨146, true, (81261/250000)⟩, ⟨359, true, (388147/1000000)⟩, ⟨357, true, (162521/500000)⟩, ⟨347, true, (81261/250000)⟩, ⟨278, true, (41043/125000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 56, [27, 53, 4, 54, 35], ⟨589, true, (153621/1000000)⟩⟩, ⟨.polynomial 17, [75, 29, 32, 24, 74, 63, 38], ⟨47, true, (136051/1000000)⟩⟩, ⟨.polynomial 18, [69, 32, 35, 26, 68, 61, 40], ⟨256, true, (136043/1000000)⟩⟩, ⟨.polynomial 21, [80, 37, 69, 72, 28, 3, 42], ⟨46, true, (29273/250000)⟩⟩, ⟨.polynomial 22, [80, 36, 77, 67, 33, 3, 46], ⟨257, true, (3659/31250)⟩⟩, ⟨.polynomial 35, [15], ⟨123, true, (77617/250000)⟩⟩, ⟨.polynomial 36, [20], ⟨13, true, (155247/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 58, 26, 80, 3, 40, 10], ⟨467, true, (2781/20000)⟩⟩]
def state40 : List Endpoint := [⟨467, true, (2781/20000)⟩, ⟨13, true, (155247/500000)⟩, ⟨123, true, (77617/250000)⟩, ⟨257, true, (3659/31250)⟩, ⟨46, true, (29273/250000)⟩, ⟨256, true, (136043/1000000)⟩, ⟨47, true, (136051/1000000)⟩, ⟨589, true, (153621/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [51, 25, 78, 81, 33, 5, 16], ⟨267, true, (71177/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 43, 21, 80, 87, 77, 18], ⟨236, true, (124523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 42, 80, 21, 88, 78, 19], ⟨237, true, (102149/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 72, 77, 1, 6, 16, 42], ⟨567, true, (139049/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [52, 28, 77, 78, 41, 10, 23], ⟨67, true, (35589/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [52, 47, 21, 78, 88, 26, 85], ⟨16, true, (204327/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [53, 46, 78, 21, 89, 27, 86], ⟨17, true, (31133/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [53, 18, 45, 76, 19, 68, 65], ⟨569, true, (202453/1000000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (202453/1000000)⟩, ⟨17, true, (31133/250000)⟩, ⟨16, true, (204327/1000000)⟩, ⟨67, true, (35589/250000)⟩, ⟨567, true, (139049/1000000)⟩, ⟨237, true, (102149/500000)⟩, ⟨236, true, (124523/1000000)⟩, ⟨267, true, (71177/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 68, 44, 22, 20, 69, 66], ⟨579, true, (31079/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [54, 18, 47, 75, 77, 71, 19], ⟨468, true, (4973/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 69, 46, 23, 78, 72, 20], ⟨478, true, (40497/200000)⟩⟩, ⟨.polynomial 39, [92, 4, 70], ⟨15, true, (77633/250000)⟩⟩, ⟨.polynomial 41, [6, 91, 68], ⟨18, true, (390327/1000000)⟩⟩, ⟨.polynomial 58, [8, 91, 66], ⟨69, true, (82089/250000)⟩⟩, ⟨.polynomial 59, [9, 93, 68], ⟨78, true, (82089/250000)⟩⟩, ⟨.polynomial 42, [13, 89, 84], ⟨234, true, (310523/1000000)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (310523/1000000)⟩, ⟨78, true, (82089/250000)⟩, ⟨69, true, (82089/250000)⟩, ⟨18, true, (390327/1000000)⟩, ⟨15, true, (77633/250000)⟩, ⟨478, true, (40497/200000)⟩, ⟨468, true, (4973/40000)⟩, ⟨579, true, (31079/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨234, true, (310523/1000000)⟩, ⟨78, true, (82089/250000)⟩, ⟨69, true, (82089/250000)⟩, ⟨18, true, (390327/1000000)⟩, ⟨15, true, (77633/250000)⟩, ⟨478, true, (40497/200000)⟩, ⟨468, true, (4973/40000)⟩, ⟨579, true, (31079/250000)⟩, ⟨569, true, (202453/1000000)⟩, ⟨17, true, (31133/250000)⟩, ⟨567, true, (139049/1000000)⟩, ⟨237, true, (102149/500000)⟩, ⟨267, true, (71177/500000)⟩, ⟨467, true, (2781/20000)⟩, ⟨13, true, (155247/500000)⟩, ⟨123, true, (77617/250000)⟩, ⟨26, true, (1071/10000)⟩, ⟨149, true, (58659/500000)⟩, ⟨358, true, (58659/500000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [11, 54, 45], ⟨239, true, (195149/500000)⟩⟩, ⟨.polynomial 60, [13, 55, 37], ⟨269, true, (164177/500000)⟩⟩, ⟨.polynomial 61, [14, 57, 39], ⟨278, true, (164177/500000)⟩⟩, ⟨.polynomial 45, [54, 50, 16], ⟨347, true, (6501/20000)⟩⟩, ⟨.polynomial 46, [52, 51, 14], ⟨357, true, (325049/1000000)⟩⟩, ⟨.polynomial 47, [53, 51, 13], ⟨359, true, (388453/1000000)⟩⟩, ⟨.polynomial 51, [48, 19, 45], ⟨146, true, (6501/20000)⟩⟩, ⟨.polynomial 52, [49, 12, 45], ⟨148, true, (77697/200000)⟩⟩]
def state43 : List Endpoint := [⟨148, true, (77697/200000)⟩, ⟨146, true, (6501/20000)⟩, ⟨359, true, (388453/1000000)⟩, ⟨357, true, (325049/1000000)⟩, ⟨347, true, (6501/20000)⟩, ⟨278, true, (164177/500000)⟩, ⟨269, true, (164177/500000)⟩, ⟨239, true, (195149/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 53, [49, 18, 47], ⟨156, true, (325049/1000000)⟩⟩, ⟨.polynomial 55, [53, 26, 52, 1, 36], ⟨489, true, (38431/250000)⟩⟩, ⟨.polynomial 56, [28, 53, 4, 54, 36], ⟨589, true, (76857/500000)⟩⟩, ⟨.polynomial 17, [75, 30, 33, 25, 74, 63, 39], ⟨47, true, (136063/1000000)⟩⟩, ⟨.polynomial 18, [69, 33, 36, 27, 68, 61, 41], ⟨256, true, (6803/50000)⟩⟩, ⟨.polynomial 21, [80, 38, 69, 72, 29, 3, 43], ⟨46, true, (117101/1000000)⟩⟩, ⟨.polynomial 22, [80, 37, 77, 67, 34, 3, 47], ⟨257, true, (1171/10000)⟩⟩, ⟨.polynomial 35, [15], ⟨123, true, (310523/1000000)⟩⟩]
def state44 : List Endpoint := [⟨123, true, (310523/1000000)⟩, ⟨257, true, (1171/10000)⟩, ⟨46, true, (117101/1000000)⟩, ⟨256, true, (6803/50000)⟩, ⟨47, true, (136063/1000000)⟩, ⟨589, true, (76857/500000)⟩, ⟨489, true, (38431/250000)⟩, ⟨156, true, (325049/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [20], ⟨13, true, (77633/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 58, 26, 80, 3, 41, 10], ⟨467, true, (34763/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [52, 25, 78, 81, 34, 5, 16], ⟨267, true, (142357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 44, 21, 80, 87, 77, 18], ⟨236, true, (1946/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [53, 43, 80, 21, 88, 78, 19], ⟨237, true, (327/1600)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 72, 77, 1, 6, 16, 43], ⟨567, true, (34763/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [53, 28, 77, 78, 42, 10, 23], ⟨67, true, (71179/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [53, 46, 77, 20, 88, 26, 85], ⟨17, true, (124547/1000000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (124547/1000000)⟩, ⟨67, true, (71179/500000)⟩, ⟨567, true, (34763/250000)⟩, ⟨237, true, (327/1600)⟩, ⟨236, true, (1946/15625)⟩, ⟨267, true, (142357/1000000)⟩, ⟨467, true, (34763/250000)⟩, ⟨13, true, (77633/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [53, 17, 45, 75, 18, 67, 64], ⟨569, true, (202569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 67, 44, 21, 19, 68, 65], ⟨579, true, (31087/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [54, 17, 47, 74, 76, 70, 18], ⟨468, true, (1943/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 68, 46, 22, 77, 71, 19], ⟨478, true, (202581/1000000)⟩⟩, ⟨.polynomial 58, [5, 88, 64], ⟨69, true, (164179/500000)⟩⟩, ⟨.polynomial 59, [6, 90, 66], ⟨78, true, (164179/500000)⟩⟩, ⟨.polynomial 43, [9, 84, 75], ⟨239, true, (3123/8000)⟩⟩, ⟨.polynomial 60, [12, 85, 67], ⟨269, true, (328357/1000000)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (328357/1000000)⟩, ⟨239, true, (3123/8000)⟩, ⟨78, true, (164179/500000)⟩, ⟨69, true, (164179/500000)⟩, ⟨478, true, (202581/1000000)⟩, ⟨468, true, (1943/15625)⟩, ⟨579, true, (31087/250000)⟩, ⟨569, true, (202569/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨269, true, (328357/1000000)⟩, ⟨239, true, (3123/8000)⟩, ⟨78, true, (164179/500000)⟩, ⟨69, true, (164179/500000)⟩, ⟨478, true, (202581/1000000)⟩, ⟨468, true, (1943/15625)⟩, ⟨579, true, (31087/250000)⟩, ⟨569, true, (202569/1000000)⟩, ⟨17, true, (124547/1000000)⟩, ⟨567, true, (34763/250000)⟩, ⟨467, true, (34763/250000)⟩, ⟨13, true, (77633/250000)⟩, ⟨123, true, (310523/1000000)⟩, ⟨26, true, (1071/10000)⟩, ⟨149, true, (58659/500000)⟩, ⟨358, true, (58659/500000)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨457, true, (53433/500000)⟩, ⟨789, true, (62001/500000)⟩, ⟨456, true, (53433/500000)⟩, ⟨689, true, (62001/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (10941370051/63001000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (2198177667/12600200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 45, [47, 43, 10], ⟨347, true, (81263/250000)⟩⟩, ⟨.polynomial 46, [45, 44, 10], ⟨357, true, (81263/250000)⟩⟩, ⟨.polynomial 47, [46, 44, 9], ⟨359, true, (388569/1000000)⟩⟩, ⟨.polynomial 51, [42, 13, 39], ⟨146, true, (81263/250000)⟩⟩, ⟨.polynomial 52, [43, 8, 39], ⟨148, true, (388581/1000000)⟩⟩, ⟨.polynomial 53, [43, 14, 41], ⟨156, true, (81263/250000)⟩⟩, ⟨.polynomial 55, [47, 20, 46, 1, 30], ⟨489, true, (153753/1000000)⟩⟩, ⟨.polynomial 56, [22, 47, 4, 48, 30], ⟨589, true, (153749/1000000)⟩⟩]
def state47 : List Endpoint := [⟨589, true, (153749/1000000)⟩, ⟨489, true, (153753/1000000)⟩, ⟨156, true, (81263/250000)⟩, ⟨148, true, (388581/1000000)⟩, ⟨146, true, (81263/250000)⟩, ⟨359, true, (388569/1000000)⟩, ⟨357, true, (81263/250000)⟩, ⟨347, true, (81263/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 17, [67, 24, 27, 19, 66, 56, 33], ⟨47, true, (136067/1000000)⟩⟩, ⟨.polynomial 18, [62, 27, 30, 21, 61, 54, 35], ⟨256, true, (68033/500000)⟩⟩, ⟨.polynomial 21, [71, 32, 62, 65, 23, 3, 37], ⟨46, true, (7319/62500)⟩⟩, ⟨.polynomial 22, [71, 31, 69, 60, 28, 3, 41], ⟨257, true, (7319/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [44, 50, 20, 70, 1, 33, 8], ⟨467, true, (139053/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [44, 19, 69, 71, 26, 3, 13], ⟨267, true, (142359/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [44, 36, 17, 71, 76, 68, 15], ⟨236, true, (15569/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 62, 67, 0, 3, 13, 34], ⟨567, true, (139053/1000000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (139053/1000000)⟩, ⟨236, true, (15569/125000)⟩, ⟨267, true, (142359/1000000)⟩, ⟨467, true, (139053/1000000)⟩, ⟨257, true, (7319/62500)⟩, ⟨46, true, (7319/62500)⟩, ⟨256, true, (68033/500000)⟩, ⟨47, true, (136067/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨567, true, (139053/1000000)⟩, ⟨267, true, (142359/1000000)⟩, ⟨467, true, (139053/1000000)⟩, ⟨47, true, (136067/1000000)⟩, ⟨156, true, (81263/250000)⟩, ⟨148, true, (388581/1000000)⟩, ⟨146, true, (81263/250000)⟩, ⟨359, true, (388569/1000000)⟩, ⟨357, true, (81263/250000)⟩, ⟨347, true, (81263/250000)⟩, ⟨78, true, (164179/500000)⟩, ⟨468, true, (1943/15625)⟩, ⟨137, true, (62001/500000)⟩, ⟨27, true, (1071/10000)⟩, ⟨136, true, (62001/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 2, 3, 7, 10, 11, 12, 13, 14, 15, 18, 21, 32, 33, 34, 41, 42, 44, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 66, 67, 68, 72, 73, 74] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [17, 11, 33, 34, 13, 3, 10], ⟨67, true, (142359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [17, 7, 15, 32, 8, 26, 23], ⟨569, true, (202613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [18, 26, 14, 11, 9, 27, 24], ⟨579, true, (124361/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [18, 7, 17, 32, 33, 29, 8], ⟨468, true, (62181/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [19, 27, 16, 12, 34, 30, 9], ⟨478, true, (202617/1000000)⟩⟩, ⟨.polynomial 40, [42, 40, 2], ⟨59, true, (310361/1000000)⟩⟩, ⟨.polynomial 59, [5, 42, 25], ⟨78, true, (328359/1000000)⟩⟩, ⟨.polynomial 44, [41, 40, 3], ⟨248, true, (155181/500000)⟩⟩]
def state49 : List Endpoint := [⟨248, true, (155181/500000)⟩, ⟨78, true, (328359/1000000)⟩, ⟨59, true, (310361/1000000)⟩, ⟨478, true, (202617/1000000)⟩, ⟨468, true, (62181/500000)⟩, ⟨579, true, (124361/1000000)⟩, ⟨569, true, (202613/1000000)⟩, ⟨67, true, (142359/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 60, [9, 40, 26], ⟨269, true, (328359/1000000)⟩⟩, ⟨.polynomial 46, [38, 37, 9], ⟨357, true, (325053/1000000)⟩⟩, ⟨.polynomial 47, [39, 37, 8], ⟨359, true, (388613/1000000)⟩⟩, ⟨.polynomial 51, [35, 13, 32], ⟨146, true, (325053/1000000)⟩⟩, ⟨.polynomial 52, [36, 7, 32], ⟨148, true, (388617/1000000)⟩⟩, ⟨.polynomial 53, [36, 13, 34], ⟨156, true, (325053/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,8, true⟩, [29, 0, 28, 43, 44, 40, 1], ⟨468, true, (62183/500000)⟩⟩]
def state50 : List Endpoint := [⟨468, true, (62183/500000)⟩, ⟨156, true, (325053/1000000)⟩, ⟨148, true, (388617/1000000)⟩, ⟨146, true, (325053/1000000)⟩, ⟨359, true, (388613/1000000)⟩, ⟨357, true, (325053/1000000)⟩, ⟨269, true, (328359/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-310361/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-155181/500000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-388613/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-388617/1000000),[])]
def factor4 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-62183/500000),[])]
def factor5 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-325053/1000000),[])]
def factor6 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-328359/1000000),[])]
def factor8 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-328359/1000000),[])]
def factor9 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-325053/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (310361/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((310361/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (155181/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((155181/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (388613/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((388613/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (388617/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((388617/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (62183/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((62183/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (325053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((325053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (328359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((328359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (328359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((328359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (325053/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((325053/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((56483/125000),(156699/200000)), ((43301/200000),(275721/500000)), ((43301/200000),(275721/500000)), ((56483/125000),(156699/200000)), ((163501/200000),1), ((31/251),(243939/500000)), ((31/251),(243941/500000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(470329/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((448481/1000000),(156699/200000)), ((43301/200000),(275721/500000)), ((43301/200000),(110777/200000)), ((56483/125000),(156699/200000)), ((163501/200000),1), ((31/251),(243939/500000)), ((31/251),(243941/500000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(522401/1000000)⟩, ⟨1,11,false,(653/1250)⟩, ⟨2,12,false,(243941/500000)⟩, ⟨3,11,false,(243939/500000)⟩, ⟨4,6,false,(834837/1000000)⟩, ⟨5,7,false,(275721/500000)⟩, ⟨6,6,false,(156699/200000)⟩, ⟨7,9,true,(56483/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmpmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def cutGroup1 : List Cut := [⟨8,6,true,(56483/125000)⟩, ⟨9,8,false,(275721/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  exact coordinate_bounds p hbox hs hstate50


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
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
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmmpmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmpmpp
