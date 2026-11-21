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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmpp

/-! The scalar contradiction of the CR/SH route Rppmpmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppp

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

def facts : List SFact := [Bracket.fact (6,2,9) false, Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((5389267365349/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-280237525179/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-99618199833/1568750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((285793971/4000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2838847/630010000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((14609300993/2761000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3020119836227/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((4469/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-365385452141/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2283510299/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,7,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1993424843331/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 3) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 7) (j := 3) (k := 6) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      rw [← sarea_cycle (V 7) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,9,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,1,6) true
    change 0 < sarea (W 8) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,1,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (6,2,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,2,3,9⟩) ht21
      (by decide : Plucker.infer ⟨6,0,2,3,9⟩ tb21 = some (Bracket.fact (6,2,9) false))
  let tb22 := (Bracket.fact (6,2,9) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨389, false, (172007842650061/251000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (70290519349939/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (172007842650061/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((172007842650061/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (550227081911/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((550227081911/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (132605579/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((132605579/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (143004649/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((143004649/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (70290519349939/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-70290519349939/251000000000000))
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
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (536009/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-536009/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (-1,[146, 235]), (-1,[136, 245]), (1,[346, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(1,[136, 259]), (-1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 2 5 1 6
def clause : Clause := [[(-1,[125, 369]), (-1,[156, 239]), (1,[126, 359]), (-1,[256, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (1,[356, 124]), (-1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [[(-1,[235, 167]), (1,[135, 267]), (-1,[125, 367]), (-1,[123, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 2 4 5 1
def clause : Clause := [[(-1,[245, 168]), (-1,[145, 268]), (-1,[125, 468]), (1,[124, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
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
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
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
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(1,[124, 157]), (-1,[125, 147]), (-1,[127, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 5 1 6 8 9
def clause : Clause := [[(-1,[168, 259]), (1,[689, 125]), (-1,[189, 256]), (-1,[169, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (9,6,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(1,[36, 259]), (-1,[369, 25]), (-1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (-1,[136, 157]), (1,[137, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C43.terms (by simpa [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.1
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 71, 20], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [84, 65, 83, 69, 20], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [67, 61, 66, 64, 10], ⟨246, true, (94699/1000000)⟩⟩, ⟨.polynomial 3, [86, 54, 83, 69, 19], ⟨235, true, (55363/500000)⟩⟩, ⟨.polynomial 4, [87, 47, 83, 70, 20], ⟨239, true, (49113/500000)⟩⟩, ⟨.polynomial 5, [3, 58, 71, 60, 7], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 6, [62, 55, 59, 58, 11], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 7, [89, 59, 83, 5, 15], ⟨13, true, (28039/250000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (28039/250000)⟩, ⟨358, true, (2259/20000)⟩, ⟨234, true, (21567/200000)⟩, ⟨239, true, (49113/500000)⟩, ⟨235, true, (55363/500000)⟩, ⟨246, true, (94699/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨69, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 33, 66, 44, 8], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 9, [64, 39, 57, 51, 13], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 10, [65, 35, 59, 46, 10], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [82, 34, 80, 38, 23], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 12, [82, 0, 81, 33, 11], ⟨789, true, (109657/1000000)⟩⟩, ⟨.polynomial 13, [39, 7, 58, 77, 61, 10, 22], ⟨136, true, (27621/200000)⟩⟩, ⟨.polynomial 14, [69, 76, 51, 10, 0, 79, 22], ⟨346, true, (7007/50000)⟩⟩, ⟨.polynomial 15, [50, 11, 64, 80, 68, 78, 20], ⟨258, true, (6401/40000)⟩⟩]
def state1 : List Endpoint := [⟨258, true, (6401/40000)⟩, ⟨346, true, (7007/50000)⟩, ⟨136, true, (27621/200000)⟩, ⟨789, true, (109657/1000000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 12, 61, 79, 64, 78, 23], ⟨136, true, (161199/1000000)⟩⟩, ⟨.polynomial 17, [54, 77, 43, 82, 7, 79, 25], ⟨469, true, (31733/200000)⟩⟩, ⟨.polynomial 18, [54, 2, 43, 83, 53, 79, 26], ⟨478, true, (5131/40000)⟩⟩, ⟨.polynomial 19, [97, 2, 60, 11, 96, 71, 24], ⟨56, true, (117477/1000000)⟩⟩, ⟨.polynomial 20, [85, 3, 61, 18, 82, 75, 24], ⟨246, true, (2861/25000)⟩⟩, ⟨.polynomial 21, [48, 100, 92, 69, 94, 66, 22], ⟨16, true, (28397/250000)⟩⟩, ⟨.polynomial 22, [85, 67, 55, 17, 84, 70, 25], ⟨126, true, (19571/125000)⟩⟩, ⟨.polynomial 23, [19, 60, 85, 78, 90, 65, 33], ⟨356, true, (60993/500000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (60993/500000)⟩, ⟨126, true, (19571/125000)⟩, ⟨16, true, (28397/250000)⟩, ⟨246, true, (2861/25000)⟩, ⟨56, true, (117477/1000000)⟩, ⟨478, true, (5131/40000)⟩, ⟨469, true, (31733/200000)⟩, ⟨136, true, (161199/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [9, 49, 71, 59, 78, 51, 26], ⟨467, true, (94097/1000000)⟩⟩, ⟨.polynomial 25, [1, 48, 70, 56, 75, 52, 27], ⟨569, true, (124673/1000000)⟩⟩, ⟨.polynomial 26, [106, 54, 102, 73, 18, 55, 30], ⟨67, true, (12297/125000)⟩⟩, ⟨.polynomial 27, [23, 55, 90, 74, 25, 56, 31], ⟨267, true, (96639/1000000)⟩⟩, ⟨.polynomial 28, [93, 55, 70, 85, 91, 62, 38], ⟨568, true, (25947/250000)⟩⟩, ⟨.polynomial 29, [23, 55, 93, 74, 27, 11, 34], ⟨269, true, (127163/1000000)⟩⟩, ⟨.polynomial 30, [111, 10, 92], ⟨25, true, (303477/1000000)⟩⟩, ⟨.polynomial 31, [93, 3, 60], ⟨257, true, (282639/1000000)⟩⟩]
def state3 : List Endpoint := [⟨257, true, (282639/1000000)⟩, ⟨25, true, (303477/1000000)⟩, ⟨269, true, (127163/1000000)⟩, ⟨568, true, (25947/250000)⟩, ⟨267, true, (96639/1000000)⟩, ⟨67, true, (12297/125000)⟩, ⟨569, true, (124673/1000000)⟩, ⟨467, true, (94097/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨257, true, (282639/1000000)⟩, ⟨25, true, (303477/1000000)⟩, ⟨269, true, (127163/1000000)⟩, ⟨568, true, (25947/250000)⟩, ⟨67, true, (12297/125000)⟩, ⟨569, true, (124673/1000000)⟩, ⟨467, true, (94097/1000000)⟩, ⟨356, true, (60993/500000)⟩, ⟨126, true, (19571/125000)⟩, ⟨16, true, (28397/250000)⟩, ⟨246, true, (2861/25000)⟩, ⟨56, true, (117477/1000000)⟩, ⟨478, true, (5131/40000)⟩, ⟨136, true, (161199/1000000)⟩, ⟨346, true, (7007/50000)⟩, ⟨789, true, (109657/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (55363/500000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 23, 25, 26, 28, 34, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 84, 85, 87, 88, 94, 95, 96, 97, 98, 101, 102, 103, 104, 106, 107, 108, 109, 110, 112, 113, 114, 115] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [62, 2, 5], ⟨259, true, (86209/250000)⟩⟩, ⟨.polynomial 33, [24, 15, 14], ⟨146, false, (143789/250000)⟩⟩, ⟨.polynomial 34, [16, 59, 8], ⟨347, true, (327237/1000000)⟩⟩, ⟨.polynomial 35, [10, 60, 47], ⟨357, true, (153993/500000)⟩⟩, ⟨.polynomial 36, [17, 60, 46], ⟨138, true, (347199/1000000)⟩⟩, ⟨.polynomial 37, [53, 11, 48], ⟨146, true, (280097/1000000)⟩⟩, ⟨.polynomial 38, [54, 18, 46], ⟨148, true, (12571/40000)⟩⟩, ⟨.polynomial 39, [47, 46, 22], ⟨189, true, (295657/1000000)⟩⟩]
def state4 : List Endpoint := [⟨189, true, (295657/1000000)⟩, ⟨148, true, (12571/40000)⟩, ⟨146, true, (280097/1000000)⟩, ⟨138, true, (347199/1000000)⟩, ⟨357, true, (153993/500000)⟩, ⟨347, true, (327237/1000000)⟩, ⟨146, false, (143789/250000)⟩, ⟨259, true, (86209/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [49, 32], ⟨269, true, (64469/500000)⟩⟩, ⟨.polynomial 41, [50, 7], ⟨149, true, (122139/1000000)⟩⟩, ⟨.polynomial 42, [29], ⟨123, true, (21567/200000)⟩⟩, ⟨.polynomial 43, [84], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 44, [72], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [49, 23, 87, 90, 85, 13, 64], ⟨567, true, (741/6250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,9, false⟩, [49, 76, 25, 91, 48, 44], ⟨69, false, (555669/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [47, 61, 86, 87, 89, 67, 9], ⟨467, true, (29841/250000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (29841/250000)⟩, ⟨69, false, (555669/1000000)⟩, ⟨567, true, (741/6250)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨149, true, (122139/1000000)⟩, ⟨269, true, (64469/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [47, 19, 85, 27, 95, 36, 82], ⟨236, true, (593/6250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [46, 59, 86, 26, 92, 70, 67], ⟨456, true, (106731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [47, 60, 87, 27, 85, 10], ⟨689, true, (12223/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 56, 87, 23, 94, 1, 68], ⟨457, true, (108799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [5, 57, 88, 24, 87, 1], ⟨789, true, (136609/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [48, 15, 29, 31, 87, 80, 16], ⟨368, true, (126189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 16, 30, 32, 21, 71, 67], ⟨569, true, (86739/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [49, 70, 31, 85, 57, 53, 93], ⟨69, false, (546557/1000000)⟩⟩]
def state6 : List Endpoint := [⟨69, false, (546557/1000000)⟩, ⟨569, true, (86739/500000)⟩, ⟨368, true, (126189/1000000)⟩, ⟨789, true, (136609/1000000)⟩, ⟨457, true, (108799/1000000)⟩, ⟨689, true, (12223/100000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨236, true, (593/6250)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [50, 71, 32, 86, 43, 85, 84], ⟨346, true, (87853/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 5,1, true⟩, [50, 2, 16, 87, 51, 70], ⟨156, false, (580457/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [49, 20, 39, 1, 49], ⟨146, false, (53959/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [50, 75, 43, 24, 88, 49], ⟨357, false, (161597/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [50, 75, 41, 35, 107, 29, 106], ⟨26, true, (131709/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [51, 76, 42, 36, 105, 17], ⟨36, true, (137409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [52, 76, 46, 26, 89, 80, 23], ⟨478, true, (2668/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [3, 17, 88, 38, 20, 94, 48], ⟨126, true, (97249/500000)⟩⟩]
def state7 : List Endpoint := [⟨126, true, (97249/500000)⟩, ⟨478, true, (2668/15625)⟩, ⟨36, true, (137409/1000000)⟩, ⟨26, true, (131709/1000000)⟩, ⟨357, false, (161597/250000)⟩, ⟨146, false, (53959/100000)⟩, ⟨156, false, (580457/1000000)⟩, ⟨346, true, (87853/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨126, true, (97249/500000)⟩, ⟨478, true, (2668/15625)⟩, ⟨36, true, (137409/1000000)⟩, ⟨26, true, (131709/1000000)⟩, ⟨146, false, (53959/100000)⟩, ⟨156, false, (580457/1000000)⟩, ⟨346, true, (87853/500000)⟩, ⟨69, false, (546557/1000000)⟩, ⟨569, true, (86739/500000)⟩, ⟨368, true, (126189/1000000)⟩, ⟨789, true, (136609/1000000)⟩, ⟨457, true, (108799/1000000)⟩, ⟨689, true, (12223/100000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨236, true, (593/6250)⟩, ⟨467, true, (29841/250000)⟩, ⟨567, true, (741/6250)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (122139/1000000)⟩, ⟨269, true, (64469/500000)⟩, ⟨136, true, (161199/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 45, 50, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [4, 42, 15, 45, 58, 0], ⟨127, true, (30627/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 43, 16, 46, 55, 22], ⟨137, true, (36849/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [7, 44, 18, 46, 72, 20, 4], ⟨37, true, (14387/62500)⟩⟩, ⟨.polynomial 45, [0, 65, 52], ⟨39, true, (6503/15625)⟩⟩, ⟨.polynomial 46, [31, 60, 4], ⟨156, false, (68979/125000)⟩⟩, ⟨.polynomial 47, [61, 25, 13], ⟨259, true, (49427/125000)⟩⟩, ⟨.polynomial 48, [12, 57, 21], ⟨347, true, (38807/100000)⟩⟩, ⟨.polynomial 49, [28, 16, 48], ⟨138, true, (95097/250000)⟩⟩]
def state8 : List Endpoint := [⟨138, true, (95097/250000)⟩, ⟨347, true, (38807/100000)⟩, ⟨259, true, (49427/125000)⟩, ⟨156, false, (68979/125000)⟩, ⟨39, true, (6503/15625)⟩, ⟨37, true, (14387/62500)⟩, ⟨137, true, (36849/250000)⟩, ⟨127, true, (30627/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [6, 57, 46], ⟨139, true, (83349/250000)⟩⟩, ⟨.polynomial 51, [60, 18, 46], ⟨378, true, (312189/1000000)⟩⟩, ⟨.polynomial 52, [19, 60, 22], ⟨389, true, (341419/1000000)⟩⟩, ⟨.polynomial 53, [56, 26, 53], ⟨146, true, (76341/250000)⟩⟩, ⟨.polynomial 54, [57, 13, 51], ⟨148, true, (22297/62500)⟩⟩, ⟨.polynomial 55, [52, 51, 23], ⟨189, true, (322609/1000000)⟩⟩, ⟨.polynomial 3, [86, 36, 84, 74, 47], ⟨235, true, (57119/500000)⟩⟩, ⟨.polynomial 56, [87, 7, 33, 75, 48], ⟨123, true, (58037/500000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (58037/500000)⟩, ⟨235, true, (57119/500000)⟩, ⟨189, true, (322609/1000000)⟩, ⟨148, true, (22297/62500)⟩, ⟨146, true, (76341/250000)⟩, ⟨389, true, (341419/1000000)⟩, ⟨378, true, (312189/1000000)⟩, ⟨139, true, (83349/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [88, 5, 12, 76, 49], ⟨239, true, (33341/250000)⟩⟩, ⟨.polynomial 5, [1, 70, 77, 71, 40], ⟨234, true, (109183/1000000)⟩⟩, ⟨.polynomial 6, [73, 10, 71, 70, 43], ⟨358, true, (31809/250000)⟩⟩, ⟨.polynomial 57, [76, 64, 18, 67, 47], ⟨157, true, (47607/500000)⟩⟩, ⟨.polynomial 11, [83, 6, 81, 61, 50], ⟨689, true, (125559/1000000)⟩⟩, ⟨.polynomial 12, [83, 0, 82, 57, 28], ⟨789, true, (34863/250000)⟩⟩, ⟨.polynomial 15, [9, 7, 14, 81, 75, 79, 47], ⟨258, true, (94931/500000)⟩⟩, ⟨.polynomial 16, [63, 8, 73, 80, 14, 79, 49], ⟨136, true, (169219/1000000)⟩⟩]
def state10 : List Endpoint := [⟨136, true, (169219/1000000)⟩, ⟨258, true, (94931/500000)⟩, ⟨789, true, (34863/250000)⟩, ⟨689, true, (125559/1000000)⟩, ⟨157, true, (47607/500000)⟩, ⟨358, true, (31809/250000)⟩, ⟨234, true, (109183/1000000)⟩, ⟨239, true, (33341/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 17, [12, 18, 64, 83, 43, 80, 51], ⟨469, true, (210801/1000000)⟩⟩, ⟨.polynomial 58, [66, 19, 11, 81, 65, 2, 52], ⟨689, true, (14267/100000)⟩⟩, ⟨.polynomial 19, [95, 2, 39, 44, 94, 78, 51], ⟨56, true, (141139/1000000)⟩⟩, ⟨.polynomial 20, [86, 3, 40, 11, 83, 81, 51], ⟨246, true, (11879/100000)⟩⟩, ⟨.polynomial 23, [13, 16, 84, 82, 42, 76, 56], ⟨356, true, (25361/200000)⟩⟩, ⟨.polynomial 24, [35, 68, 80, 16, 22, 70, 52], ⟨467, true, (124071/1000000)⟩⟩, ⟨.polynomial 26, [100, 72, 97, 81, 48, 46, 54], ⟨67, true, (24843/200000)⟩⟩, ⟨.polynomial 59, [13, 73, 89, 82, 15, 1, 56], ⟨267, true, (25413/250000)⟩⟩]
def state11 : List Endpoint := [⟨267, true, (25413/250000)⟩, ⟨67, true, (24843/200000)⟩, ⟨467, true, (124071/1000000)⟩, ⟨356, true, (25361/200000)⟩, ⟨246, true, (11879/100000)⟩, ⟨56, true, (141139/1000000)⟩, ⟨689, true, (14267/100000)⟩, ⟨469, true, (210801/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [14, 72, 90, 82, 16, 7, 57], ⟨269, true, (136307/1000000)⟩⟩, ⟨.polynomial 30, [36, 6, 89], ⟨25, true, (45731/125000)⟩⟩, ⟨.polynomial 60, [100, 99, 14], ⟨15, true, (140607/500000)⟩⟩, ⟨.polynomial 61, [4, 97, 71], ⟨69, true, (62043/200000)⟩⟩, ⟨.polynomial 62, [98, 65, 14], ⟨78, false, (644043/1000000)⟩⟩, ⟨.polynomial 63, [9, 5, 7], ⟨247, true, (344513/1000000)⟩⟩, ⟨.polynomial 31, [94, 6, 54], ⟨257, true, (78303/250000)⟩⟩, ⟨.polynomial 32, [95, 6, 47], ⟨259, true, (80557/200000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (80557/200000)⟩, ⟨257, true, (78303/250000)⟩, ⟨247, true, (344513/1000000)⟩, ⟨78, false, (644043/1000000)⟩, ⟨69, true, (62043/200000)⟩, ⟨15, true, (140607/500000)⟩, ⟨25, true, (45731/125000)⟩, ⟨269, true, (136307/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨259, true, (80557/200000)⟩, ⟨257, true, (78303/250000)⟩, ⟨247, true, (344513/1000000)⟩, ⟨78, false, (644043/1000000)⟩, ⟨69, true, (62043/200000)⟩, ⟨15, true, (140607/500000)⟩, ⟨25, true, (45731/125000)⟩, ⟨267, true, (25413/250000)⟩, ⟨67, true, (24843/200000)⟩, ⟨467, true, (124071/1000000)⟩, ⟨356, true, (25361/200000)⟩, ⟨246, true, (11879/100000)⟩, ⟨56, true, (141139/1000000)⟩, ⟨689, true, (14267/100000)⟩, ⟨136, true, (169219/1000000)⟩, ⟨157, true, (47607/500000)⟩, ⟨358, true, (31809/250000)⟩, ⟨234, true, (109183/1000000)⟩, ⟨239, true, (33341/250000)⟩, ⟨123, true, (58037/500000)⟩, ⟨148, true, (22297/62500)⟩, ⟨378, true, (312189/1000000)⟩, ⟨156, false, (68979/125000)⟩, ⟨137, true, (36849/250000)⟩, ⟨127, true, (30627/200000)⟩, ⟨126, true, (97249/500000)⟩, ⟨26, true, (131709/1000000)⟩, ⟨346, true, (87853/500000)⟩, ⟨69, false, (546557/1000000)⟩, ⟨457, true, (108799/1000000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨567, true, (741/6250)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22, 23, 24, 27, 30, 35, 38, 39, 40, 43, 46, 47, 51, 53, 56, 57, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [35, 27, 14], ⟨146, false, (53157/100000)⟩⟩, ⟨.polynomial 34, [28, 60, 10], ⟨347, true, (392777/1000000)⟩⟩, ⟨.polynomial 35, [12, 61, 33], ⟨357, true, (67673/200000)⟩⟩, ⟨.polynomial 37, [56, 12, 54], ⟨146, true, (310071/1000000)⟩⟩, ⟨.polynomial 64, [19, 35, 55], ⟨156, true, (153387/500000)⟩⟩, ⟨.polynomial 65, [9, 48], ⟨269, true, (68723/500000)⟩⟩, ⟨.polynomial 41, [55, 5], ⟨149, true, (67013/500000)⟩⟩, ⟨.polynomial 43, [12], ⟨13, true, (140607/500000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (140607/500000)⟩, ⟨149, true, (67013/500000)⟩, ⟨269, true, (68723/500000)⟩, ⟨156, true, (153387/500000)⟩, ⟨146, true, (310071/1000000)⟩, ⟨357, true, (67673/200000)⟩, ⟨347, true, (392777/1000000)⟩, ⟨146, false, (53157/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [52, 19, 83, 34, 82, 9, 37], ⟨567, true, (1964/15625)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [50, 24, 82, 83, 84, 39, 5], ⟨467, true, (62761/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [38, 55, 80, 18, 86, 40, 64], ⟨457, true, (54531/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [39, 56, 81, 19, 80, 24], ⟨789, true, (35591/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [15, 58, 83, 20, 88, 1, 67], ⟨456, true, (13371/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [52, 26, 17, 84, 92, 81, 31], ⟨236, true, (48641/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 10, 39, 25, 14, 68, 66], ⟨569, true, (20259/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [53, 68, 39, 17, 82, 52], ⟨257, false, (14389/25000)⟩⟩]
def state14 : List Endpoint := [⟨257, false, (14389/25000)⟩, ⟨569, true, (20259/100000)⟩, ⟨236, true, (48641/500000)⟩, ⟨456, true, (13371/125000)⟩, ⟨789, true, (35591/250000)⟩, ⟨457, true, (54531/500000)⟩, ⟨467, true, (62761/500000)⟩, ⟨567, true, (1964/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [53, 11, 41, 80, 59, 56, 88], ⟨69, false, (543571/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [54, 12, 42, 81, 34, 80, 79], ⟨346, true, (177301/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [2, 9, 25, 82, 86, 34, 39], ⟨368, true, (134463/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [54, 15, 33, 1, 54], ⟨146, false, (21199/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [55, 73, 43, 18, 83, 54], ⟨357, false, (615329/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [55, 16, 35, 31, 100, 27, 99], ⟨26, true, (36419/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [56, 17, 36, 32, 99, 14], ⟨36, true, (144167/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [57, 38, 46, 20, 84, 78, 43], ⟨478, true, (194819/1000000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (194819/1000000)⟩, ⟨36, true, (144167/1000000)⟩, ⟨26, true, (36419/250000)⟩, ⟨357, false, (615329/1000000)⟩, ⟨146, false, (21199/40000)⟩, ⟨368, true, (134463/1000000)⟩, ⟨346, true, (177301/1000000)⟩, ⟨69, false, (543571/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [3, 15, 83, 34, 43, 89, 48], ⟨126, true, (105529/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [5, 76, 15, 78, 91, 0], ⟨127, true, (158819/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [6, 77, 16, 79, 88, 40], ⟨137, true, (151477/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [49, 78, 18, 42, 104, 19, 4], ⟨37, true, (12071/50000)⟩⟩, ⟨.polynomial 66, [6, 40, 92], ⟨25, true, (75963/200000)⟩⟩, ⟨.polynomial 45, [1, 99, 86], ⟨39, true, (21371/50000)⟩⟩, ⟨.polynomial 46, [67, 94, 5], ⟨156, false, (66909/125000)⟩⟩, ⟨.polynomial 47, [95, 25, 16], ⟨259, true, (108259/250000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (108259/250000)⟩, ⟨156, false, (66909/125000)⟩, ⟨39, true, (21371/50000)⟩, ⟨25, true, (75963/200000)⟩, ⟨37, true, (12071/50000)⟩, ⟨137, true, (151477/1000000)⟩, ⟨127, true, (158819/1000000)⟩, ⟨126, true, (105529/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨259, true, (108259/250000)⟩, ⟨156, false, (66909/125000)⟩, ⟨39, true, (21371/50000)⟩, ⟨25, true, (75963/200000)⟩, ⟨137, true, (151477/1000000)⟩, ⟨127, true, (158819/1000000)⟩, ⟨126, true, (105529/500000)⟩, ⟨478, true, (194819/1000000)⟩, ⟨26, true, (36419/250000)⟩, ⟨368, true, (134463/1000000)⟩, ⟨346, true, (177301/1000000)⟩, ⟨69, false, (543571/1000000)⟩, ⟨569, true, (20259/100000)⟩, ⟨236, true, (48641/500000)⟩, ⟨456, true, (13371/125000)⟩, ⟨789, true, (35591/250000)⟩, ⟨457, true, (54531/500000)⟩, ⟨467, true, (62761/500000)⟩, ⟨567, true, (1964/15625)⟩, ⟨13, true, (140607/500000)⟩, ⟨149, true, (67013/500000)⟩, ⟨69, true, (62043/200000)⟩, ⟨15, true, (140607/500000)⟩, ⟨689, true, (14267/100000)⟩, ⟨136, true, (169219/1000000)⟩, ⟨358, true, (31809/250000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 10, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 36, 37, 45, 46, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [10, 52, 17], ⟨347, true, (395823/1000000)⟩⟩, ⟨.polynomial 49, [25, 10, 44], ⟨138, true, (198341/500000)⟩⟩, ⟨.polynomial 50, [6, 52, 42], ⟨139, true, (337477/1000000)⟩⟩, ⟨.polynomial 51, [55, 12, 42], ⟨378, true, (320463/1000000)⟩⟩, ⟨.polynomial 52, [13, 55, 27], ⟨389, true, (370133/1000000)⟩⟩, ⟨.polynomial 53, [51, 22, 49], ⟨146, true, (155761/500000)⟩⟩, ⟨.polynomial 54, [52, 13, 47], ⟨148, true, (380819/1000000)⟩⟩, ⟨.polynomial 55, [48, 47, 22], ⟨189, true, (82091/250000)⟩⟩]
def state17 : List Endpoint := [⟨189, true, (82091/250000)⟩, ⟨148, true, (380819/1000000)⟩, ⟨146, true, (155761/500000)⟩, ⟨389, true, (370133/1000000)⟩, ⟨378, true, (320463/1000000)⟩, ⟨139, true, (337477/1000000)⟩, ⟨138, true, (198341/500000)⟩, ⟨347, true, (395823/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [80, 33, 78, 69, 43], ⟨235, true, (116753/1000000)⟩⟩, ⟨.polynomial 56, [81, 7, 28, 70, 44], ⟨123, true, (29833/250000)⟩⟩, ⟨.polynomial 4, [82, 5, 12, 71, 45], ⟨239, true, (28079/200000)⟩⟩, ⟨.polynomial 5, [1, 65, 72, 66, 38], ⟨234, true, (109623/1000000)⟩⟩, ⟨.polynomial 6, [68, 10, 66, 65, 41], ⟨358, true, (32383/250000)⟩⟩, ⟨.polynomial 57, [71, 59, 18, 62, 45], ⟨157, true, (19203/200000)⟩⟩, ⟨.polynomial 12, [77, 37, 76, 52, 25], ⟨789, true, (71573/500000)⟩⟩, ⟨.polynomial 67, [66, 18, 36, 6, 17, 72, 45], ⟨36, true, (147799/1000000)⟩⟩]
def state18 : List Endpoint := [⟨36, true, (147799/1000000)⟩, ⟨789, true, (71573/500000)⟩, ⟨157, true, (19203/200000)⟩, ⟨358, true, (32383/250000)⟩, ⟨234, true, (109623/1000000)⟩, ⟨239, true, (28079/200000)⟩, ⟨123, true, (29833/250000)⟩, ⟨235, true, (116753/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 15, [9, 7, 14, 76, 70, 74, 45], ⟨258, true, (197079/1000000)⟩⟩, ⟨.polynomial 16, [59, 8, 68, 75, 14, 74, 47], ⟨136, true, (34131/200000)⟩⟩, ⟨.polynomial 17, [12, 18, 60, 78, 38, 75, 49], ⟨469, true, (114491/500000)⟩⟩, ⟨.polynomial 58, [62, 19, 11, 76, 61, 2, 50], ⟨689, true, (1199/8000)⟩⟩, ⟨.polynomial 19, [89, 2, 34, 39, 88, 73, 49], ⟨56, true, (141769/1000000)⟩⟩, ⟨.polynomial 20, [81, 3, 35, 11, 78, 76, 49], ⟨246, true, (59741/500000)⟩⟩, ⟨.polynomial 23, [13, 16, 79, 77, 35, 71, 54], ⟨356, true, (3221/25000)⟩⟩, ⟨.polynomial 24, [33, 64, 75, 16, 22, 66, 50], ⟨467, true, (64287/500000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (64287/500000)⟩, ⟨356, true, (3221/25000)⟩, ⟨246, true, (59741/500000)⟩, ⟨56, true, (141769/1000000)⟩, ⟨689, true, (1199/8000)⟩, ⟨469, true, (114491/500000)⟩, ⟨136, true, (34131/200000)⟩, ⟨258, true, (197079/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 26, [94, 68, 46, 76, 43, 42, 52], ⟨67, true, (127039/1000000)⟩⟩, ⟨.polynomial 27, [16, 69, 83, 77, 15, 43, 53], ⟨267, true, (103137/1000000)⟩⟩, ⟨.polynomial 29, [14, 68, 85, 77, 16, 7, 55], ⟨269, true, (69853/500000)⟩⟩, ⟨.polynomial 30, [35, 6, 84], ⟨25, true, (76089/200000)⟩⟩, ⟨.polynomial 60, [95, 94, 14], ⟨15, true, (56403/200000)⟩⟩, ⟨.polynomial 61, [4, 92, 67], ⟨69, true, (313039/1000000)⟩⟩, ⟨.polynomial 62, [93, 63, 15], ⟨78, false, (640349/1000000)⟩⟩, ⟨.polynomial 63, [9, 5, 7], ⟨247, true, (351193/1000000)⟩⟩]
def state20 : List Endpoint := [⟨247, true, (351193/1000000)⟩, ⟨78, false, (640349/1000000)⟩, ⟨69, true, (313039/1000000)⟩, ⟨15, true, (56403/200000)⟩, ⟨25, true, (76089/200000)⟩, ⟨269, true, (69853/500000)⟩, ⟨267, true, (103137/1000000)⟩, ⟨67, true, (127039/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [89, 6, 50], ⟨257, true, (321833/1000000)⟩⟩, ⟨.polynomial 32, [90, 6, 45], ⟨259, true, (13603/31250)⟩⟩, ⟨.polynomial 33, [63, 44, 16], ⟨146, false, (528539/1000000)⟩⟩, ⟨.polynomial 34, [45, 87, 11], ⟨347, true, (3191/8000)⟩⟩, ⟨.polynomial 35, [13, 88, 54], ⟨357, true, (21721/62500)⟩⟩, ⟨.polynomial 37, [83, 13, 81], ⟨146, true, (157287/500000)⟩⟩, ⟨.polynomial 64, [24, 56, 82], ⟨156, true, (314711/1000000)⟩⟩, ⟨.polynomial 41, [81, 4], ⟨149, true, (134853/1000000)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (134853/1000000)⟩, ⟨156, true, (314711/1000000)⟩, ⟨146, true, (157287/500000)⟩, ⟨357, true, (21721/62500)⟩, ⟨347, true, (3191/8000)⟩, ⟨146, false, (528539/1000000)⟩, ⟨259, true, (13603/31250)⟩, ⟨257, true, (321833/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 43, [11], ⟨13, true, (56403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [78, 19, 109, 49, 108, 8, 57], ⟨567, true, (127233/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 80, 105, 17, 111, 56, 89], ⟨457, true, (109191/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [54, 81, 106, 18, 105, 23], ⟨789, true, (144379/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [13, 83, 108, 19, 113, 1, 92], ⟨456, true, (107067/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [78, 25, 15, 109, 117, 106, 34], ⟨236, true, (24507/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [78, 8, 52, 24, 12, 93, 91], ⟨569, true, (4317/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,5, true⟩, [79, 93, 52, 15, 107, 78], ⟨257, false, (22763/40000)⟩⟩]
def state22 : List Endpoint := [⟨257, false, (22763/40000)⟩, ⟨569, true, (4317/20000)⟩, ⟨236, true, (24507/250000)⟩, ⟨456, true, (107067/1000000)⟩, ⟨789, true, (144379/1000000)⟩, ⟨457, true, (109191/1000000)⟩, ⟨567, true, (127233/1000000)⟩, ⟨13, true, (56403/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨257, false, (22763/40000)⟩, ⟨569, true, (4317/20000)⟩, ⟨236, true, (24507/250000)⟩, ⟨456, true, (107067/1000000)⟩, ⟨789, true, (144379/1000000)⟩, ⟨457, true, (109191/1000000)⟩, ⟨567, true, (127233/1000000)⟩, ⟨13, true, (56403/200000)⟩, ⟨149, true, (134853/1000000)⟩, ⟨156, true, (314711/1000000)⟩, ⟨146, true, (157287/500000)⟩, ⟨357, true, (21721/62500)⟩, ⟨347, true, (3191/8000)⟩, ⟨69, true, (313039/1000000)⟩, ⟨15, true, (56403/200000)⟩, ⟨25, true, (76089/200000)⟩, ⟨269, true, (69853/500000)⟩, ⟨267, true, (103137/1000000)⟩, ⟨467, true, (64287/500000)⟩, ⟨356, true, (3221/25000)⟩, ⟨56, true, (141769/1000000)⟩, ⟨689, true, (1199/8000)⟩, ⟨136, true, (34131/200000)⟩, ⟨36, true, (147799/1000000)⟩, ⟨157, true, (19203/200000)⟩, ⟨358, true, (32383/250000)⟩, ⟨234, true, (109623/1000000)⟩, ⟨123, true, (29833/250000)⟩, ⟨235, true, (116753/1000000)⟩, ⟨148, true, (380819/1000000)⟩, ⟨378, true, (320463/1000000)⟩, ⟨156, false, (66909/125000)⟩, ⟨137, true, (151477/1000000)⟩, ⟨127, true, (158819/1000000)⟩, ⟨126, true, (105529/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 34, 35, 36, 38, 39, 41, 44, 49, 52, 53, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [40, 9, 34, 66, 45, 43, 74], ⟨69, false, (542717/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [41, 10, 35, 67, 27, 66, 65], ⟨346, true, (22233/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [42, 11, 36, 68, 43, 60], ⟨146, false, (131979/250000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [3, 9, 20, 69, 73, 28, 33], ⟨368, true, (136793/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [42, 14, 26, 2, 69, 41], ⟨356, false, (367219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [43, 60, 37, 17, 33, 74, 45], ⟨257, false, (70633/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [44, 61, 38, 18, 71, 43], ⟨357, false, (610673/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [44, 16, 29, 26, 88, 22, 87], ⟨26, true, (74483/500000)⟩⟩]
def state23 : List Endpoint := [⟨26, true, (74483/500000)⟩, ⟨357, false, (610673/1000000)⟩, ⟨257, false, (70633/125000)⟩, ⟨356, false, (367219/1000000)⟩, ⟨368, true, (136793/1000000)⟩, ⟨146, false, (131979/250000)⟩, ⟨346, true, (22233/125000)⟩, ⟨69, false, (542717/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [45, 32, 40, 19, 71, 65, 37], ⟨478, true, (103561/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [2, 15, 70, 28, 36, 76, 42], ⟨126, true, (215179/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [7, 63, 28, 65, 78, 0], ⟨127, true, (40041/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [8, 64, 29, 66, 76, 48, 6], ⟨357, false, (305307/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 65, 30, 67, 76, 34], ⟨137, true, (152321/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [44, 66, 19, 37, 28, 93, 5], ⟨27, true, (7649/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [45, 67, 20, 38, 93, 21, 37], ⟨37, true, (4943/20000)⟩⟩, ⟨.polynomial 66, [7, 35, 81], ⟨25, true, (76747/200000)⟩⟩]
def state24 : List Endpoint := [⟨25, true, (76747/200000)⟩, ⟨37, true, (4943/20000)⟩, ⟨27, true, (7649/50000)⟩, ⟨137, true, (152321/1000000)⟩, ⟨357, false, (305307/500000)⟩, ⟨127, true, (40041/250000)⟩, ⟨126, true, (215179/1000000)⟩, ⟨478, true, (103561/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [1, 88, 75], ⟨39, true, (8663/20000)⟩⟩, ⟨.polynomial 46, [57, 83, 7], ⟨156, false, (531151/1000000)⟩⟩, ⟨.polynomial 47, [84, 34, 19], ⟨259, true, (112139/250000)⟩⟩, ⟨.polynomial 48, [17, 80, 37], ⟨347, true, (199719/500000)⟩⟩, ⟨.polynomial 49, [42, 16, 72], ⟨138, true, (6257/15625)⟩⟩, ⟨.polynomial 50, [8, 80, 70], ⟨139, true, (338321/1000000)⟩⟩, ⟨.polynomial 51, [83, 18, 70], ⟨378, true, (322793/1000000)⟩⟩, ⟨.polynomial 52, [19, 83, 44], ⟨389, true, (94917/250000)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (94917/250000)⟩, ⟨378, true, (322793/1000000)⟩, ⟨139, true, (338321/1000000)⟩, ⟨138, true, (6257/15625)⟩, ⟨347, true, (199719/500000)⟩, ⟨259, true, (112139/250000)⟩, ⟨156, false, (531151/1000000)⟩, ⟨39, true, (8663/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [79, 15, 74], ⟨148, true, (196561/500000)⟩⟩, ⟨.polynomial 55, [75, 74, 29], ⟨189, true, (330379/1000000)⟩⟩, ⟨.polynomial 3, [107, 51, 105, 96, 70], ⟨235, true, (117157/1000000)⟩⟩, ⟨.polynomial 56, [108, 6, 34, 97, 71], ⟨123, true, (15017/125000)⟩⟩, ⟨.polynomial 4, [109, 4, 11, 98, 72], ⟨239, true, (143083/1000000)⟩⟩, ⟨.polynomial 5, [1, 92, 99, 93, 65], ⟨234, true, (109731/1000000)⟩⟩, ⟨.polynomial 57, [97, 85, 19, 88, 71], ⟨157, true, (19241/200000)⟩⟩, ⟨.polynomial 68, [98, 84, 21, 0, 13], ⟨127, true, (160487/1000000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (160487/1000000)⟩, ⟨157, true, (19241/200000)⟩, ⟨234, true, (109731/1000000)⟩, ⟨239, true, (143083/1000000)⟩, ⟨123, true, (15017/125000)⟩, ⟨235, true, (117157/1000000)⟩, ⟨189, true, (330379/1000000)⟩, ⟨148, true, (196561/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, true, (160487/1000000)⟩, ⟨157, true, (19241/200000)⟩, ⟨234, true, (109731/1000000)⟩, ⟨239, true, (143083/1000000)⟩, ⟨123, true, (15017/125000)⟩, ⟨235, true, (117157/1000000)⟩, ⟨189, true, (330379/1000000)⟩, ⟨148, true, (196561/500000)⟩, ⟨378, true, (322793/1000000)⟩, ⟨139, true, (338321/1000000)⟩, ⟨138, true, (6257/15625)⟩, ⟨347, true, (199719/500000)⟩, ⟨259, true, (112139/250000)⟩, ⟨156, false, (531151/1000000)⟩, ⟨39, true, (8663/20000)⟩, ⟨25, true, (76747/200000)⟩, ⟨27, true, (7649/50000)⟩, ⟨357, false, (305307/500000)⟩, ⟨126, true, (215179/1000000)⟩, ⟨26, true, (74483/500000)⟩, ⟨257, false, (70633/125000)⟩, ⟨346, true, (22233/125000)⟩, ⟨69, false, (542717/1000000)⟩, ⟨569, true, (4317/20000)⟩, ⟨236, true, (24507/250000)⟩, ⟨456, true, (107067/1000000)⟩, ⟨457, true, (109191/1000000)⟩, ⟨567, true, (127233/1000000)⟩, ⟨13, true, (56403/200000)⟩, ⟨149, true, (134853/1000000)⟩, ⟨146, true, (157287/500000)⟩, ⟨69, true, (313039/1000000)⟩, ⟨15, true, (56403/200000)⟩, ⟨689, true, (1199/8000)⟩, ⟨136, true, (34131/200000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 30, 31, 33, 34, 35, 37, 38, 39, 40, 42, 45, 46, 53, 54, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [62, 53, 34, 1, 13], ⟨137, true, (152423/1000000)⟩⟩, ⟨.polynomial 12, [73, 34, 72, 48, 23], ⟨789, true, (72303/500000)⟩⟩, ⟨.polynomial 67, [62, 17, 33, 7, 16, 68, 41], ⟨36, true, (149597/1000000)⟩⟩, ⟨.polynomial 15, [10, 8, 13, 72, 66, 70, 41], ⟨258, true, (199589/1000000)⟩⟩, ⟨.polynomial 16, [55, 9, 64, 71, 13, 70, 43], ⟨136, true, (170909/1000000)⟩⟩, ⟨.polynomial 17, [35, 17, 56, 74, 34, 71, 45], ⟨469, true, (47293/200000)⟩⟩, ⟨.polynomial 58, [58, 18, 12, 72, 57, 2, 46], ⟨689, true, (152653/1000000)⟩⟩, ⟨.polynomial 19, [85, 2, 32, 35, 84, 69, 45], ⟨56, true, (141949/1000000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (141949/1000000)⟩, ⟨689, true, (152653/1000000)⟩, ⟨469, true, (47293/200000)⟩, ⟨136, true, (170909/1000000)⟩, ⟨258, true, (199589/1000000)⟩, ⟨36, true, (149597/1000000)⟩, ⟨789, true, (72303/500000)⟩, ⟨137, true, (152423/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 20, [77, 3, 33, 12, 74, 72, 45], ⟨246, true, (119641/1000000)⟩⟩, ⟨.polynomial 23, [14, 39, 75, 73, 33, 67, 50], ⟨356, true, (129497/1000000)⟩⟩, ⟨.polynomial 24, [31, 60, 71, 17, 21, 62, 46], ⟨467, true, (32699/250000)⟩⟩, ⟨.polynomial 26, [90, 64, 43, 72, 39, 38, 48], ⟨67, true, (127733/1000000)⟩⟩, ⟨.polynomial 27, [17, 65, 79, 73, 16, 39, 49], ⟨267, true, (51753/500000)⟩⟩, ⟨.polynomial 29, [15, 64, 81, 73, 17, 7, 51], ⟨269, true, (8811/62500)⟩⟩, ⟨.polynomial 30, [33, 6, 80], ⟨25, true, (76783/200000)⟩⟩, ⟨.polynomial 60, [91, 90, 16], ⟨15, true, (56441/200000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (56441/200000)⟩, ⟨25, true, (76783/200000)⟩, ⟨269, true, (8811/62500)⟩, ⟨267, true, (51753/500000)⟩, ⟨67, true, (127733/1000000)⟩, ⟨467, true, (32699/250000)⟩, ⟨356, true, (129497/1000000)⟩, ⟨246, true, (119641/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 61, [4, 88, 63], ⟨69, true, (313733/1000000)⟩⟩, ⟨.polynomial 62, [89, 59, 15], ⟨78, false, (638889/1000000)⟩⟩, ⟨.polynomial 63, [9, 5, 7], ⟨247, true, (353943/1000000)⟩⟩, ⟨.polynomial 31, [85, 6, 46], ⟨257, true, (323739/1000000)⟩⟩, ⟨.polynomial 32, [86, 6, 43], ⟨259, true, (224913/500000)⟩⟩, ⟨.polynomial 33, [59, 42, 16], ⟨146, false, (263861/500000)⟩⟩, ⟨.polynomial 34, [43, 83, 11], ⟨347, true, (20083/50000)⟩⟩, ⟨.polynomial 35, [13, 84, 50], ⟨357, true, (34973/100000)⟩⟩]
def state29 : List Endpoint := [⟨357, true, (34973/100000)⟩, ⟨347, true, (20083/50000)⟩, ⟨146, false, (263861/500000)⟩, ⟨259, true, (224913/500000)⟩, ⟨257, true, (323739/1000000)⟩, ⟨247, true, (353943/1000000)⟩, ⟨78, false, (638889/1000000)⟩, ⟨69, true, (313733/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [79, 13, 77], ⟨146, true, (79199/250000)⟩⟩, ⟨.polynomial 64, [26, 52, 78], ⟨156, true, (158219/500000)⟩⟩, ⟨.polynomial 70, [34, 43], ⟨358, true, (65061/500000)⟩⟩, ⟨.polynomial 41, [78, 5], ⟨149, true, (5403/40000)⟩⟩, ⟨.polynomial 43, [12], ⟨13, true, (56441/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [75, 20, 106, 48, 105, 9, 55], ⟨567, true, (25519/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [52, 77, 102, 18, 108, 55, 86], ⟨457, true, (54617/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [53, 78, 103, 19, 102, 24], ⟨789, true, (72541/500000)⟩⟩]
def state30 : List Endpoint := [⟨789, true, (72541/500000)⟩, ⟨457, true, (54617/500000)⟩, ⟨567, true, (25519/200000)⟩, ⟨13, true, (56441/200000)⟩, ⟨149, true, (5403/40000)⟩, ⟨358, true, (65061/500000)⟩, ⟨156, true, (158219/500000)⟩, ⟨146, true, (79199/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [14, 80, 105, 20, 110, 1, 89], ⟨456, true, (21421/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 26, 16, 106, 114, 103, 36], ⟨236, true, (49157/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,5, true⟩, [75, 9, 52, 25, 103, 74], ⟨256, false, (290467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [76, 10, 53, 26, 14, 91, 89], ⟨569, true, (221969/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, false⟩, [77, 91, 36, 17, 103, 94], ⟨157, true, (77/800)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [77, 11, 55, 103, 82, 80, 111], ⟨69, false, (542531/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [78, 12, 56, 104, 40, 103, 102], ⟨346, true, (178001/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [79, 13, 57, 105, 80, 97], ⟨146, false, (523007/1000000)⟩⟩]
def state31 : List Endpoint := [⟨146, false, (523007/1000000)⟩, ⟨346, true, (178001/1000000)⟩, ⟨69, false, (542531/1000000)⟩, ⟨157, true, (77/800)⟩, ⟨569, true, (221969/1000000)⟩, ⟨256, false, (290467/1000000)⟩, ⟨236, true, (49157/500000)⟩, ⟨456, true, (21421/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨146, false, (523007/1000000)⟩, ⟨346, true, (178001/1000000)⟩, ⟨69, false, (542531/1000000)⟩, ⟨157, true, (77/800)⟩, ⟨569, true, (221969/1000000)⟩, ⟨256, false, (290467/1000000)⟩, ⟨236, true, (49157/500000)⟩, ⟨456, true, (21421/200000)⟩, ⟨789, true, (72541/500000)⟩, ⟨457, true, (54617/500000)⟩, ⟨567, true, (25519/200000)⟩, ⟨13, true, (56441/200000)⟩, ⟨149, true, (5403/40000)⟩, ⟨358, true, (65061/500000)⟩, ⟨146, true, (79199/250000)⟩, ⟨357, true, (34973/100000)⟩, ⟨347, true, (20083/50000)⟩, ⟨69, true, (313733/1000000)⟩, ⟨25, true, (76783/200000)⟩, ⟨269, true, (8811/62500)⟩, ⟨267, true, (51753/500000)⟩, ⟨467, true, (32699/250000)⟩, ⟨356, true, (129497/1000000)⟩, ⟨56, true, (141949/1000000)⟩, ⟨689, true, (152653/1000000)⟩, ⟨136, true, (170909/1000000)⟩, ⟨36, true, (149597/1000000)⟩, ⟨137, true, (152423/1000000)⟩, ⟨127, true, (160487/1000000)⟩, ⟨123, true, (15017/125000)⟩, ⟨148, true, (196561/500000)⟩, ⟨378, true, (322793/1000000)⟩, ⟨156, false, (531151/1000000)⟩, ⟨27, true, (7649/50000)⟩, ⟨257, false, (70633/125000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 23, 25, 26, 27, 29, 30, 32, 33, 35, 37, 39, 40, 44, 47, 48, 53, 56, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [34, 10, 20, 66, 70, 13, 31], ⟨368, true, (137619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [39, 15, 26, 2, 66, 38], ⟨356, false, (364707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [40, 57, 29, 18, 67, 39], ⟨357, false, (304797/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [40, 6, 30, 18, 66, 60, 33], ⟨478, true, (212751/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [1, 14, 65, 26, 85, 22, 37], ⟨26, true, (150123/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [2, 15, 66, 27, 34, 72, 33], ⟨126, true, (3379/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [6, 59, 27, 61, 75, 46, 11], ⟨257, false, (112783/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [7, 60, 28, 62, 75, 1], ⟨127, true, (161859/1000000)⟩⟩]
def state32 : List Endpoint := [⟨127, true, (161859/1000000)⟩, ⟨257, false, (112783/200000)⟩, ⟨126, true, (3379/15625)⟩, ⟨26, true, (150123/1000000)⟩, ⟨478, true, (212751/1000000)⟩, ⟨357, false, (304797/500000)⟩, ⟨356, false, (364707/1000000)⟩, ⟨368, true, (137619/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [8, 61, 29, 63, 73, 45, 6], ⟨357, false, (75959/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 62, 30, 64, 73, 34], ⟨137, true, (38449/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [42, 63, 20, 13, 28, 90, 5], ⟨27, true, (9643/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [43, 64, 21, 14, 90, 22, 37], ⟨37, true, (24911/100000)⟩⟩, ⟨.polynomial 66, [7, 35, 78], ⟨25, true, (24067/62500)⟩⟩, ⟨.polynomial 45, [1, 85, 72], ⟨39, true, (43511/100000)⟩⟩, ⟨.polynomial 71, [90, 89, 17], ⟨15, true, (1129/4000)⟩⟩, ⟨.polynomial 46, [55, 81, 9], ⟨156, false, (265037/500000)⟩⟩]
def state33 : List Endpoint := [⟨156, false, (265037/500000)⟩, ⟨15, true, (1129/4000)⟩, ⟨39, true, (43511/100000)⟩, ⟨25, true, (24067/62500)⟩, ⟨37, true, (24911/100000)⟩, ⟨27, true, (9643/62500)⟩, ⟨137, true, (38449/250000)⟩, ⟨357, false, (75959/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 47, [82, 35, 20], ⟨259, true, (91189/200000)⟩⟩, ⟨.polynomial 48, [18, 78, 38], ⟨347, true, (401797/1000000)⟩⟩, ⟨.polynomial 49, [43, 17, 70], ⟨138, true, (50191/125000)⟩⟩, ⟨.polynomial 50, [9, 78, 68], ⟨139, true, (84949/250000)⟩⟩, ⟨.polynomial 51, [81, 19, 68], ⟨378, true, (323619/1000000)⟩⟩, ⟨.polynomial 52, [20, 81, 45], ⟨389, true, (47909/125000)⟩⟩, ⟨.polynomial 54, [77, 18, 72], ⟨148, true, (398751/1000000)⟩⟩, ⟨.polynomial 55, [73, 72, 31], ⟨189, true, (165541/500000)⟩⟩]
def state34 : List Endpoint := [⟨189, true, (165541/500000)⟩, ⟨148, true, (398751/1000000)⟩, ⟨389, true, (47909/125000)⟩, ⟨378, true, (323619/1000000)⟩, ⟨139, true, (84949/250000)⟩, ⟨138, true, (50191/125000)⟩, ⟨347, true, (401797/1000000)⟩, ⟨259, true, (91189/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 3, [105, 37, 103, 94, 68], ⟨235, true, (117261/1000000)⟩⟩, ⟨.polynomial 56, [106, 6, 36, 95, 69], ⟨123, true, (120359/1000000)⟩⟩, ⟨.polynomial 4, [107, 4, 12, 96, 70], ⟨239, true, (72031/500000)⟩⟩, ⟨.polynomial 5, [1, 90, 97, 91, 63], ⟨234, true, (109761/1000000)⟩⟩, ⟨.polynomial 57, [95, 83, 20, 86, 69], ⟨157, true, (96443/1000000)⟩⟩, ⟨.polynomial 67, [89, 16, 46, 4, 15, 95, 68], ⟨36, true, (30031/200000)⟩⟩, ⟨.polynomial 15, [7, 5, 11, 99, 93, 97, 68], ⟨258, true, (200587/1000000)⟩⟩, ⟨.polynomial 16, [82, 6, 91, 98, 11, 97, 70], ⟨136, true, (17113/100000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (17113/100000)⟩, ⟨258, true, (200587/1000000)⟩, ⟨36, true, (30031/200000)⟩, ⟨157, true, (96443/1000000)⟩, ⟨234, true, (109761/1000000)⟩, ⟨239, true, (72031/500000)⟩, ⟨123, true, (120359/1000000)⟩, ⟨235, true, (117261/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨136, true, (17113/100000)⟩, ⟨258, true, (200587/1000000)⟩, ⟨36, true, (30031/200000)⟩, ⟨157, true, (96443/1000000)⟩, ⟨234, true, (109761/1000000)⟩, ⟨239, true, (72031/500000)⟩, ⟨123, true, (120359/1000000)⟩, ⟨235, true, (117261/1000000)⟩, ⟨189, true, (165541/500000)⟩, ⟨148, true, (398751/1000000)⟩, ⟨378, true, (323619/1000000)⟩, ⟨347, true, (401797/1000000)⟩, ⟨259, true, (91189/200000)⟩, ⟨156, false, (265037/500000)⟩, ⟨15, true, (1129/4000)⟩, ⟨27, true, (9643/62500)⟩, ⟨137, true, (38449/250000)⟩, ⟨357, false, (75959/125000)⟩, ⟨127, true, (161859/1000000)⟩, ⟨257, false, (112783/200000)⟩, ⟨126, true, (3379/15625)⟩, ⟨26, true, (150123/1000000)⟩, ⟨346, true, (178001/1000000)⟩, ⟨69, false, (542531/1000000)⟩, ⟨569, true, (221969/1000000)⟩, ⟨236, true, (49157/500000)⟩, ⟨456, true, (21421/200000)⟩, ⟨457, true, (54617/500000)⟩, ⟨567, true, (25519/200000)⟩, ⟨13, true, (56441/200000)⟩, ⟨149, true, (5403/40000)⟩, ⟨146, true, (79199/250000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 33, 34, 36, 38, 39, 41, 42, 43, 44, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 17, [31, 12, 48, 66, 30, 63, 37], ⟨469, true, (120233/500000)⟩⟩, ⟨.polynomial 58, [50, 13, 9, 64, 49, 2, 38], ⟨689, true, (153881/1000000)⟩⟩, ⟨.polynomial 19, [77, 2, 28, 31, 76, 61, 37], ⟨56, true, (142029/1000000)⟩⟩, ⟨.polynomial 20, [69, 3, 29, 9, 66, 64, 37], ⟨246, true, (119713/1000000)⟩⟩, ⟨.polynomial 23, [11, 35, 67, 65, 29, 59, 42], ⟨356, true, (8117/62500)⟩⟩, ⟨.polynomial 24, [27, 52, 63, 14, 16, 54, 38], ⟨467, true, (131891/1000000)⟩⟩, ⟨.polynomial 26, [82, 56, 20, 64, 35, 34, 40], ⟨67, true, (63951/500000)⟩⟩, ⟨.polynomial 27, [14, 57, 71, 65, 13, 35, 41], ⟨267, true, (103599/1000000)⟩⟩]
def state36 : List Endpoint := [⟨267, true, (103599/1000000)⟩, ⟨67, true, (63951/500000)⟩, ⟨467, true, (131891/1000000)⟩, ⟨356, true, (8117/62500)⟩, ⟨246, true, (119713/1000000)⟩, ⟨56, true, (142029/1000000)⟩, ⟨689, true, (153881/1000000)⟩, ⟨469, true, (120233/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [12, 56, 73, 65, 14, 7, 43], ⟨269, true, (28319/200000)⟩⟩, ⟨.polynomial 30, [30, 6, 72], ⟨25, true, (6018/15625)⟩⟩, ⟨.polynomial 60, [83, 82, 13], ⟨15, true, (282443/1000000)⟩⟩, ⟨.polynomial 61, [4, 80, 55], ⟨69, true, (156951/500000)⟩⟩, ⟨.polynomial 31, [75, 4, 40], ⟨257, true, (162097/500000)⟩⟩, ⟨.polynomial 32, [76, 4, 37], ⟨259, true, (114141/250000)⟩⟩, ⟨.polynomial 34, [36, 72, 8], ⟨347, true, (100723/250000)⟩⟩, ⟨.polynomial 35, [10, 73, 43], ⟨357, true, (350467/1000000)⟩⟩]
def state37 : List Endpoint := [⟨357, true, (350467/1000000)⟩, ⟨347, true, (100723/250000)⟩, ⟨259, true, (114141/250000)⟩, ⟨257, true, (162097/500000)⟩, ⟨69, true, (156951/500000)⟩, ⟨15, true, (282443/1000000)⟩, ⟨25, true, (6018/15625)⟩, ⟨269, true, (28319/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [68, 10, 66], ⟨146, true, (317891/1000000)⟩⟩, ⟨.polynomial 64, [20, 45, 67], ⟨156, true, (158519/500000)⟩⟩, ⟨.polynomial 70, [28, 35], ⟨358, true, (65693/500000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (282443/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [63, 16, 94, 41, 93, 7, 47], ⟨567, true, (31923/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 65, 90, 14, 96, 47, 74], ⟨457, true, (54623/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [45, 66, 91, 15, 90, 20], ⟨789, true, (72671/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 21, 11, 93, 101, 90, 28], ⟨236, true, (98417/1000000)⟩⟩]
def state38 : List Endpoint := [⟨236, true, (98417/1000000)⟩, ⟨789, true, (72671/500000)⟩, ⟨457, true, (54623/500000)⟩, ⟨567, true, (31923/250000)⟩, ⟨13, true, (282443/1000000)⟩, ⟨358, true, (65693/500000)⟩, ⟨156, true, (158519/500000)⟩, ⟨146, true, (317891/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [63, 22, 12, 94, 99, 78, 77], ⟨456, true, (53581/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 8, 45, 21, 11, 78, 76], ⟨569, true, (224859/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [63, 8, 46, 89, 68, 66, 97], ⟨69, false, (542467/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [64, 9, 47, 90, 31, 89, 88], ⟨346, true, (178037/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [65, 10, 48, 91, 66, 83], ⟨146, false, (521723/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [48, 8, 21, 92, 96, 10, 39], ⟨368, true, (27617/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [65, 13, 30, 2, 92, 64], ⟨356, false, (2271/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [66, 83, 47, 16, 38, 97, 68], ⟨257, false, (140591/250000)⟩⟩]
def state39 : List Endpoint := [⟨257, false, (140591/250000)⟩, ⟨356, false, (2271/6250)⟩, ⟨368, true, (27617/200000)⟩, ⟨146, false, (521723/1000000)⟩, ⟨346, true, (178037/1000000)⟩, ⟨69, false, (542467/1000000)⟩, ⟨569, true, (224859/1000000)⟩, ⟨456, true, (53581/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 35, 48, 16, 92, 86, 41], ⟨478, true, (107627/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [50, 12, 91, 28, 111, 23, 48], ⟨26, true, (15081/100000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [51, 13, 92, 29, 40, 98, 52], ⟨126, true, (10851/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 85, 29, 87, 100, 0], ⟨127, true, (81197/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 86, 30, 88, 98, 70, 5], ⟨357, false, (60677/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 87, 31, 89, 98, 37], ⟨137, true, (77107/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [51, 88, 17, 41, 28, 115, 4], ⟨27, true, (6191/40000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [52, 89, 18, 42, 115, 19, 41], ⟨37, true, (249719/1000000)⟩⟩]
def state40 : List Endpoint := [⟨37, true, (249719/1000000)⟩, ⟨27, true, (6191/40000)⟩, ⟨137, true, (77107/500000)⟩, ⟨357, false, (60677/100000)⟩, ⟨127, true, (81197/500000)⟩, ⟨126, true, (10851/50000)⟩, ⟨26, true, (15081/100000)⟩, ⟨478, true, (107627/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨37, true, (249719/1000000)⟩, ⟨27, true, (6191/40000)⟩, ⟨137, true, (77107/500000)⟩, ⟨357, false, (60677/100000)⟩, ⟨127, true, (81197/500000)⟩, ⟨126, true, (10851/50000)⟩, ⟨26, true, (15081/100000)⟩, ⟨478, true, (107627/500000)⟩, ⟨257, false, (140591/250000)⟩, ⟨368, true, (27617/200000)⟩, ⟨346, true, (178037/1000000)⟩, ⟨69, false, (542467/1000000)⟩, ⟨569, true, (224859/1000000)⟩, ⟨456, true, (53581/500000)⟩, ⟨236, true, (98417/1000000)⟩, ⟨789, true, (72671/500000)⟩, ⟨457, true, (54623/500000)⟩, ⟨567, true, (31923/250000)⟩, ⟨13, true, (282443/1000000)⟩, ⟨358, true, (65693/500000)⟩, ⟨146, true, (317891/1000000)⟩, ⟨69, true, (156951/500000)⟩, ⟨15, true, (282443/1000000)⟩, ⟨269, true, (28319/200000)⟩, ⟨467, true, (131891/1000000)⟩, ⟨56, true, (142029/1000000)⟩, ⟨689, true, (153881/1000000)⟩, ⟨136, true, (17113/100000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 28, 29, 31, 34, 37, 38, 40, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [6, 25, 59], ⟨25, true, (385839/1000000)⟩⟩, ⟨.polynomial 45, [1, 66, 53], ⟨39, true, (435719/1000000)⟩⟩, ⟨.polynomial 46, [35, 61, 7], ⟨156, false, (52931/100000)⟩⟩, ⟨.polynomial 47, [62, 26, 15], ⟨259, true, (229727/500000)⟩⟩, ⟨.polynomial 48, [14, 58, 28], ⟨347, true, (25183/62500)⟩⟩, ⟨.polynomial 49, [32, 14, 50], ⟨138, true, (80443/200000)⟩⟩, ⟨.polynomial 50, [8, 58, 48], ⟨139, true, (170107/500000)⟩⟩, ⟨.polynomial 51, [61, 16, 48], ⟨378, true, (64817/200000)⟩⟩]
def state41 : List Endpoint := [⟨378, true, (64817/200000)⟩, ⟨139, true, (170107/500000)⟩, ⟨138, true, (80443/200000)⟩, ⟨347, true, (25183/62500)⟩, ⟨259, true, (229727/500000)⟩, ⟨156, false, (52931/100000)⟩, ⟨39, true, (435719/1000000)⟩, ⟨25, true, (385839/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [17, 61, 34], ⟨389, true, (192483/500000)⟩⟩, ⟨.polynomial 54, [57, 16, 52], ⟨148, true, (200627/500000)⟩⟩, ⟨.polynomial 55, [53, 52, 25], ⟨189, true, (165671/500000)⟩⟩, ⟨.polynomial 3, [85, 30, 83, 74, 48], ⟨235, true, (117483/1000000)⟩⟩, ⟨.polynomial 56, [86, 6, 30, 75, 49], ⟨123, true, (60261/500000)⟩⟩, ⟨.polynomial 4, [87, 4, 11, 76, 50], ⟨239, true, (144467/1000000)⟩⟩, ⟨.polynomial 5, [1, 70, 77, 71, 43], ⟨234, true, (109783/1000000)⟩⟩, ⟨.polynomial 57, [75, 63, 19, 66, 49], ⟨157, true, (96519/1000000)⟩⟩]
def state42 : List Endpoint := [⟨157, true, (96519/1000000)⟩, ⟨234, true, (109783/1000000)⟩, ⟨239, true, (144467/1000000)⟩, ⟨123, true, (60261/500000)⟩, ⟨235, true, (117483/1000000)⟩, ⟨189, true, (165671/500000)⟩, ⟨148, true, (200627/500000)⟩, ⟨389, true, (192483/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 67, [69, 15, 37, 4, 14, 75, 48], ⟨36, true, (37611/250000)⟩⟩, ⟨.polynomial 15, [7, 5, 11, 79, 73, 77, 48], ⟨258, true, (201149/1000000)⟩⟩, ⟨.polynomial 16, [62, 6, 71, 78, 11, 77, 50], ⟨136, true, (171263/1000000)⟩⟩, ⟨.polynomial 58, [64, 15, 8, 78, 63, 1, 52], ⟨689, true, (30897/200000)⟩⟩, ⟨.polynomial 19, [91, 1, 33, 38, 90, 75, 51], ⟨56, true, (71051/500000)⟩⟩, ⟨.polynomial 20, [83, 2, 34, 8, 80, 78, 51], ⟨246, true, (59883/500000)⟩⟩, ⟨.polynomial 23, [10, 42, 81, 79, 36, 73, 56], ⟨356, true, (130113/1000000)⟩⟩, ⟨.polynomial 24, [33, 66, 77, 13, 18, 68, 52], ⟨467, true, (66193/500000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (66193/500000)⟩, ⟨356, true, (130113/1000000)⟩, ⟨246, true, (59883/500000)⟩, ⟨56, true, (71051/500000)⟩, ⟨689, true, (30897/200000)⟩, ⟨136, true, (171263/1000000)⟩, ⟨258, true, (201149/1000000)⟩, ⟨36, true, (37611/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 26, [96, 70, 46, 78, 42, 41, 54], ⟨67, true, (127989/1000000)⟩⟩, ⟨.polynomial 27, [13, 71, 85, 79, 12, 42, 55], ⟨267, true, (5183/50000)⟩⟩, ⟨.polynomial 72, [14, 70, 86, 79, 13, 38, 56], ⟨269, true, (2218/15625)⟩⟩, ⟨.polynomial 30, [33, 6, 86], ⟨25, true, (48239/125000)⟩⟩, ⟨.polynomial 60, [97, 96, 12], ⟨15, true, (282519/1000000)⟩⟩, ⟨.polynomial 61, [4, 94, 69], ⟨69, true, (313989/1000000)⟩⟩, ⟨.polynomial 31, [89, 4, 47], ⟨257, true, (5068/15625)⟩⟩, ⟨.polynomial 32, [90, 4, 43], ⟨259, true, (459811/1000000)⟩⟩]
def state44 : List Endpoint := [⟨259, true, (459811/1000000)⟩, ⟨257, true, (5068/15625)⟩, ⟨69, true, (313989/1000000)⟩, ⟨15, true, (282519/1000000)⟩, ⟨25, true, (48239/125000)⟩, ⟨269, true, (2218/15625)⟩, ⟨267, true, (5183/50000)⟩, ⟨67, true, (127989/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 34, [42, 86, 8], ⟨347, true, (403423/1000000)⟩⟩, ⟨.polynomial 35, [10, 87, 50], ⟨357, true, (70161/200000)⟩⟩, ⟨.polynomial 37, [82, 10, 80], ⟨146, true, (159193/500000)⟩⟩, ⟨.polynomial 64, [19, 52, 81], ⟨156, true, (317211/1000000)⟩⟩, ⟨.polynomial 70, [28, 39], ⟨358, true, (131861/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (282519/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [77, 16, 108, 44, 107, 7, 54], ⟨567, true, (127733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [50, 79, 104, 14, 110, 52, 88], ⟨457, true, (109257/1000000)⟩⟩]
def state45 : List Endpoint := [⟨457, true, (109257/1000000)⟩, ⟨567, true, (127733/1000000)⟩, ⟨13, true, (282519/1000000)⟩, ⟨358, true, (131861/1000000)⟩, ⟨156, true, (317211/1000000)⟩, ⟨146, true, (159193/500000)⟩, ⟨357, true, (70161/200000)⟩, ⟨347, true, (403423/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [51, 80, 105, 15, 104, 20], ⟨789, true, (145463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 21, 11, 107, 115, 104, 27], ⟨236, true, (4923/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [77, 22, 12, 108, 113, 92, 91], ⟨456, true, (53609/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [77, 8, 48, 21, 11, 92, 90], ⟨569, true, (226243/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [77, 8, 49, 103, 82, 80, 111], ⟨69, false, (33903/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [78, 9, 50, 104, 30, 103, 102], ⟨346, true, (11129/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [79, 10, 51, 105, 80, 97], ⟨146, false, (520813/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [55, 8, 21, 106, 110, 10, 39], ⟨368, true, (69189/500000)⟩⟩]
def state46 : List Endpoint := [⟨368, true, (69189/500000)⟩, ⟨146, false, (520813/1000000)⟩, ⟨346, true, (11129/62500)⟩, ⟨69, false, (33903/62500)⟩, ⟨569, true, (226243/1000000)⟩, ⟨456, true, (53609/500000)⟩, ⟨236, true, (4923/50000)⟩, ⟨789, true, (145463/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨368, true, (69189/500000)⟩, ⟨146, false, (520813/1000000)⟩, ⟨346, true, (11129/62500)⟩, ⟨69, false, (33903/62500)⟩, ⟨569, true, (226243/1000000)⟩, ⟨456, true, (53609/500000)⟩, ⟨236, true, (4923/50000)⟩, ⟨789, true, (145463/1000000)⟩, ⟨457, true, (109257/1000000)⟩, ⟨567, true, (127733/1000000)⟩, ⟨13, true, (282519/1000000)⟩, ⟨358, true, (131861/1000000)⟩, ⟨146, true, (159193/500000)⟩, ⟨357, true, (70161/200000)⟩, ⟨347, true, (403423/1000000)⟩, ⟨69, true, (313989/1000000)⟩, ⟨15, true, (282519/1000000)⟩, ⟨25, true, (48239/125000)⟩, ⟨269, true, (2218/15625)⟩, ⟨467, true, (66193/500000)⟩, ⟨356, true, (130113/1000000)⟩, ⟨56, true, (71051/500000)⟩, ⟨689, true, (30897/200000)⟩, ⟨136, true, (171263/1000000)⟩, ⟨36, true, (37611/250000)⟩, ⟨157, true, (96519/1000000)⟩, ⟨123, true, (60261/500000)⟩, ⟨235, true, (117483/1000000)⟩, ⟨148, true, (200627/500000)⟩, ⟨156, false, (52931/100000)⟩, ⟨27, true, (6191/40000)⟩, ⟨137, true, (77107/500000)⟩, ⟨357, false, (60677/100000)⟩, ⟨127, true, (81197/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 24, 25, 27, 28, 29, 31, 32, 35, 36, 38, 45, 49, 50, 51, 52, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [37, 12, 23, 2, 64, 36], ⟨356, false, (362713/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [38, 55, 32, 15, 28, 69, 40], ⟨257, false, (70233/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [38, 27, 33, 15, 64, 58, 30], ⟨478, true, (108187/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [35, 12, 63, 23, 83, 20, 33], ⟨26, true, (151141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [36, 13, 64, 24, 30, 70, 37], ⟨126, true, (108699/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 57, 24, 59, 72, 0], ⟨127, true, (32549/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 58, 25, 60, 70, 42, 5], ⟨357, false, (606183/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 59, 26, 61, 70, 30], ⟨137, true, (154507/1000000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (154507/1000000)⟩, ⟨357, false, (606183/1000000)⟩, ⟨127, true, (32549/200000)⟩, ⟨126, true, (108699/500000)⟩, ⟨26, true, (151141/1000000)⟩, ⟨478, true, (108187/500000)⟩, ⟨257, false, (70233/125000)⟩, ⟨356, false, (362713/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [37, 60, 17, 33, 25, 87, 4], ⟨27, true, (77533/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [38, 61, 18, 34, 87, 19, 33], ⟨37, true, (12503/50000)⟩⟩, ⟨.polynomial 66, [6, 31, 75], ⟨25, true, (386243/1000000)⟩⟩, ⟨.polynomial 45, [1, 82, 69], ⟨39, true, (21803/50000)⟩⟩, ⟨.polynomial 46, [51, 77, 7], ⟨156, false, (132233/250000)⟩⟩, ⟨.polynomial 47, [78, 31, 17], ⟨259, true, (92239/200000)⟩⟩, ⟨.polynomial 48, [16, 74, 33], ⟨347, true, (8069/20000)⟩⟩, ⟨.polynomial 49, [38, 15, 66], ⟨138, true, (402641/1000000)⟩⟩]
def state48 : List Endpoint := [⟨138, true, (402641/1000000)⟩, ⟨347, true, (8069/20000)⟩, ⟨259, true, (92239/200000)⟩, ⟨156, false, (132233/250000)⟩, ⟨39, true, (21803/50000)⟩, ⟨25, true, (386243/1000000)⟩, ⟨37, true, (12503/50000)⟩, ⟨27, true, (77533/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 50, [8, 74, 64], ⟨139, true, (340507/1000000)⟩⟩, ⟨.polynomial 51, [77, 17, 64], ⟨378, true, (162189/500000)⟩⟩, ⟨.polynomial 52, [18, 77, 40], ⟨389, true, (385863/1000000)⟩⟩, ⟨.polynomial 54, [73, 16, 68], ⟨148, true, (201187/500000)⟩⟩, ⟨.polynomial 55, [69, 68, 27], ⟨189, true, (331463/1000000)⟩⟩, ⟨.polynomial 3, [101, 32, 99, 90, 64], ⟨235, true, (117567/1000000)⟩⟩, ⟨.polynomial 56, [102, 6, 32, 91, 65], ⟨123, true, (12061/100000)⟩⟩, ⟨.polynomial 4, [103, 4, 11, 92, 66], ⟨239, true, (28937/200000)⟩⟩]
def state49 : List Endpoint := [⟨239, true, (28937/200000)⟩, ⟨123, true, (12061/100000)⟩, ⟨235, true, (117567/1000000)⟩, ⟨189, true, (331463/1000000)⟩, ⟨148, true, (201187/500000)⟩, ⟨389, true, (385863/1000000)⟩, ⟨378, true, (162189/500000)⟩, ⟨139, true, (340507/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 5, [1, 86, 93, 87, 59], ⟨234, true, (21959/200000)⟩⟩, ⟨.polynomial 57, [91, 79, 19, 82, 65], ⟨157, true, (12071/125000)⟩⟩, ⟨.polynomial 67, [85, 15, 41, 4, 14, 91, 64], ⟨36, true, (30117/200000)⟩⟩, ⟨.polynomial 15, [7, 5, 11, 95, 89, 93, 64], ⟨258, true, (25177/125000)⟩⟩, ⟨.polynomial 16, [78, 6, 87, 94, 11, 93, 66], ⟨136, true, (171331/1000000)⟩⟩, ⟨.polynomial 58, [80, 15, 8, 94, 79, 1, 68], ⟨689, true, (7739/50000)⟩⟩, ⟨.polynomial 19, [107, 1, 35, 40, 106, 91, 67], ⟨56, true, (142143/1000000)⟩⟩, ⟨.polynomial 20, [99, 2, 36, 8, 96, 94, 67], ⟨246, true, (119797/1000000)⟩⟩]
def state50 : List Endpoint := [⟨246, true, (119797/1000000)⟩, ⟨56, true, (142143/1000000)⟩, ⟨689, true, (7739/50000)⟩, ⟨136, true, (171331/1000000)⟩, ⟨258, true, (25177/125000)⟩, ⟨36, true, (30117/200000)⟩, ⟨157, true, (12071/125000)⟩, ⟨234, true, (21959/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨246, true, (119797/1000000)⟩, ⟨56, true, (142143/1000000)⟩, ⟨689, true, (7739/50000)⟩, ⟨136, true, (171331/1000000)⟩, ⟨36, true, (30117/200000)⟩, ⟨157, true, (12071/125000)⟩, ⟨234, true, (21959/200000)⟩, ⟨239, true, (28937/200000)⟩, ⟨123, true, (12061/100000)⟩, ⟨235, true, (117567/1000000)⟩, ⟨148, true, (201187/500000)⟩, ⟨378, true, (162189/500000)⟩, ⟨347, true, (8069/20000)⟩, ⟨156, false, (132233/250000)⟩, ⟨27, true, (77533/500000)⟩, ⟨137, true, (154507/1000000)⟩, ⟨357, false, (606183/1000000)⟩, ⟨127, true, (32549/200000)⟩, ⟨126, true, (108699/500000)⟩, ⟨26, true, (151141/1000000)⟩, ⟨257, false, (70233/125000)⟩, ⟨346, true, (11129/62500)⟩, ⟨69, false, (33903/62500)⟩, ⟨569, true, (226243/1000000)⟩, ⟨456, true, (53609/500000)⟩, ⟨236, true, (4923/50000)⟩, ⟨457, true, (109257/1000000)⟩, ⟨567, true, (127733/1000000)⟩, ⟨13, true, (282519/1000000)⟩, ⟨146, true, (159193/500000)⟩, ⟨15, true, (282519/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 23, 24, 25, 26, 27, 28, 30, 34, 35, 36, 37, 38, 40, 41, 42, 44, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 23, [9, 29, 62, 60, 25, 54, 37], ⟨356, true, (16277/125000)⟩⟩, ⟨.polynomial 24, [22, 47, 58, 11, 13, 49, 33], ⟨467, true, (13261/100000)⟩⟩, ⟨.polynomial 26, [77, 51, 32, 59, 30, 29, 35], ⟨67, true, (128021/1000000)⟩⟩, ⟨.polynomial 27, [12, 52, 66, 60, 11, 30, 36], ⟨267, true, (103687/1000000)⟩⟩, ⟨.polynomial 72, [13, 51, 67, 60, 12, 27, 37], ⟨269, true, (142191/1000000)⟩⟩, ⟨.polynomial 30, [24, 6, 67], ⟨25, true, (96571/250000)⟩⟩, ⟨.polynomial 60, [78, 77, 11], ⟨15, true, (35321/125000)⟩⟩, ⟨.polynomial 61, [4, 75, 50], ⟨69, true, (314021/1000000)⟩⟩]
def state51 : List Endpoint := [⟨69, true, (314021/1000000)⟩, ⟨15, true, (35321/125000)⟩, ⟨25, true, (96571/250000)⟩, ⟨269, true, (142191/1000000)⟩, ⟨267, true, (103687/1000000)⟩, ⟨67, true, (128021/1000000)⟩, ⟨467, true, (13261/100000)⟩, ⟨356, true, (16277/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 31, [70, 4, 35], ⟨257, true, (16221/50000)⟩⟩, ⟨.polynomial 32, [71, 4, 32], ⟨259, true, (230717/500000)⟩⟩, ⟨.polynomial 34, [31, 67, 8], ⟨347, true, (201837/500000)⟩⟩, ⟨.polynomial 35, [10, 68, 38], ⟨357, true, (350949/1000000)⟩⟩, ⟨.polynomial 37, [63, 10, 61], ⟨146, true, (31861/100000)⟩⟩, ⟨.polynomial 64, [18, 40, 62], ⟨156, true, (317301/1000000)⟩⟩, ⟨.polynomial 70, [25, 30], ⟨358, true, (66083/500000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (35321/125000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (35321/125000)⟩, ⟨358, true, (66083/500000)⟩, ⟨156, true, (317301/1000000)⟩, ⟨146, true, (31861/100000)⟩, ⟨357, true, (350949/1000000)⟩, ⟨347, true, (201837/500000)⟩, ⟨259, true, (230717/500000)⟩, ⟨257, true, (16221/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [58, 16, 89, 35, 88, 7, 42], ⟨567, true, (15969/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [39, 60, 85, 14, 91, 41, 69], ⟨457, true, (27317/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [40, 61, 86, 15, 85, 20], ⟨789, true, (145519/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 21, 11, 88, 96, 85, 26], ⟨236, true, (24621/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [58, 22, 12, 89, 94, 73, 72], ⟨456, true, (21449/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 8, 39, 21, 11, 73, 71], ⟨569, true, (226927/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [58, 8, 40, 84, 63, 61, 92], ⟨69, false, (542439/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [59, 9, 41, 85, 29, 84, 83], ⟨346, true, (178077/1000000)⟩⟩]
def state53 : List Endpoint := [⟨346, true, (178077/1000000)⟩, ⟨69, false, (542439/1000000)⟩, ⟨569, true, (226927/1000000)⟩, ⟨456, true, (21449/200000)⟩, ⟨236, true, (24621/250000)⟩, ⟨789, true, (145519/1000000)⟩, ⟨457, true, (27317/250000)⟩, ⟨567, true, (15969/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [60, 10, 42, 86, 61, 78], ⟨146, false, (520363/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [45, 8, 21, 87, 91, 10, 36], ⟨368, true, (5541/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [60, 13, 29, 2, 87, 59], ⟨356, false, (362411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [61, 78, 42, 16, 36, 92, 63], ⟨257, false, (561521/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [61, 33, 43, 16, 87, 81, 38], ⟨478, true, (216873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [45, 12, 86, 28, 106, 23, 43], ⟨26, true, (151327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [46, 13, 87, 29, 38, 93, 47], ⟨126, true, (21763/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 80, 29, 82, 95, 0], ⟨127, true, (162927/1000000)⟩⟩]
def state54 : List Endpoint := [⟨127, true, (162927/1000000)⟩, ⟨126, true, (21763/100000)⟩, ⟨26, true, (151327/1000000)⟩, ⟨478, true, (216873/1000000)⟩, ⟨257, false, (561521/1000000)⟩, ⟨356, false, (362411/1000000)⟩, ⟨368, true, (5541/40000)⟩, ⟨146, false, (520363/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨127, true, (162927/1000000)⟩, ⟨126, true, (21763/100000)⟩, ⟨26, true, (151327/1000000)⟩, ⟨478, true, (216873/1000000)⟩, ⟨257, false, (561521/1000000)⟩, ⟨356, false, (362411/1000000)⟩, ⟨368, true, (5541/40000)⟩, ⟨146, false, (520363/1000000)⟩, ⟨346, true, (178077/1000000)⟩, ⟨69, false, (542439/1000000)⟩, ⟨569, true, (226927/1000000)⟩, ⟨456, true, (21449/200000)⟩, ⟨236, true, (24621/250000)⟩, ⟨789, true, (145519/1000000)⟩, ⟨457, true, (27317/250000)⟩, ⟨567, true, (15969/125000)⟩, ⟨13, true, (35321/125000)⟩, ⟨358, true, (66083/500000)⟩, ⟨146, true, (31861/100000)⟩, ⟨69, true, (314021/1000000)⟩, ⟨15, true, (35321/125000)⟩, ⟨25, true, (96571/250000)⟩, ⟨269, true, (142191/1000000)⟩, ⟨467, true, (13261/100000)⟩, ⟨56, true, (142143/1000000)⟩, ⟨689, true, (7739/50000)⟩, ⟨136, true, (171331/1000000)⟩, ⟨36, true, (30117/200000)⟩, ⟨157, true, (12071/125000)⟩, ⟨156, false, (132233/250000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 24, 25, 26, 27, 30, 33, 34, 35, 36, 37, 45, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 48, 23, 50, 60, 32, 5], ⟨357, false, (121179/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 49, 24, 51, 60, 27], ⟨137, true, (154653/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [31, 50, 17, 30, 23, 77, 4], ⟨27, true, (31043/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [32, 51, 18, 31, 77, 19, 30], ⟨37, true, (25023/100000)⟩⟩, ⟨.polynomial 66, [6, 28, 65], ⟨25, true, (38647/100000)⟩⟩, ⟨.polynomial 45, [1, 72, 59], ⟨39, true, (43623/100000)⟩⟩, ⟨.polynomial 46, [41, 67, 7], ⟨156, false, (5287/10000)⟩⟩, ⟨.polynomial 47, [68, 29, 17], ⟨259, true, (231059/500000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (231059/500000)⟩, ⟨156, false, (5287/10000)⟩, ⟨39, true, (43623/100000)⟩, ⟨25, true, (38647/100000)⟩, ⟨37, true, (25023/100000)⟩, ⟨27, true, (31043/200000)⟩, ⟨137, true, (154653/1000000)⟩, ⟨357, false, (121179/200000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [16, 64, 31], ⟨347, true, (403687/1000000)⟩⟩, ⟨.polynomial 49, [35, 15, 56], ⟨138, true, (50357/125000)⟩⟩, ⟨.polynomial 50, [8, 64, 54], ⟨139, true, (340653/1000000)⟩⟩, ⟨.polynomial 51, [67, 17, 54], ⟨378, true, (12981/40000)⟩⟩, ⟨.polynomial 52, [18, 67, 37], ⟨389, true, (77261/200000)⟩⟩, ⟨.polynomial 54, [63, 16, 58], ⟨148, true, (402873/1000000)⟩⟩, ⟨.polynomial 55, [59, 58, 27], ⟨189, true, (331519/1000000)⟩⟩, ⟨.polynomial 3, [91, 32, 89, 80, 54], ⟨235, true, (117621/1000000)⟩⟩]
def state56 : List Endpoint := [⟨235, true, (117621/1000000)⟩, ⟨189, true, (331519/1000000)⟩, ⟨148, true, (402873/1000000)⟩, ⟨389, true, (77261/200000)⟩, ⟨378, true, (12981/40000)⟩, ⟨139, true, (340653/1000000)⟩, ⟨138, true, (50357/125000)⟩, ⟨347, true, (403687/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 56, [92, 6, 32, 81, 55], ⟨123, true, (120657/1000000)⟩⟩, ⟨.polynomial 4, [93, 4, 11, 82, 56], ⟨239, true, (144793/1000000)⟩⟩, ⟨.polynomial 5, [1, 76, 83, 77, 49], ⟨234, true, (109801/1000000)⟩⟩, ⟨.polynomial 57, [81, 69, 19, 72, 55], ⟨157, true, (48297/500000)⟩⟩, ⟨.polynomial 67, [75, 15, 39, 4, 14, 81, 54], ⟨36, true, (150661/1000000)⟩⟩, ⟨.polynomial 15, [7, 5, 11, 85, 79, 83, 54], ⟨258, true, (201547/1000000)⟩⟩, ⟨.polynomial 16, [68, 6, 77, 84, 11, 83, 56], ⟨136, true, (171369/1000000)⟩⟩, ⟨.polynomial 58, [70, 15, 8, 84, 69, 1, 58], ⟨689, true, (154933/1000000)⟩⟩]
def state57 : List Endpoint := [⟨689, true, (154933/1000000)⟩, ⟨136, true, (171369/1000000)⟩, ⟨258, true, (201547/1000000)⟩, ⟨36, true, (150661/1000000)⟩, ⟨157, true, (48297/500000)⟩, ⟨234, true, (109801/1000000)⟩, ⟨239, true, (144793/1000000)⟩, ⟨123, true, (120657/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 19, [97, 1, 35, 40, 96, 81, 57], ⟨56, true, (28433/200000)⟩⟩, ⟨.polynomial 20, [89, 2, 36, 8, 86, 84, 57], ⟨246, true, (119813/1000000)⟩⟩, ⟨.polynomial 23, [10, 44, 87, 85, 38, 79, 62], ⟨356, true, (130269/1000000)⟩⟩, ⟨.polynomial 24, [35, 72, 83, 13, 18, 74, 58], ⟨467, true, (132711/1000000)⟩⟩, ⟨.polynomial 26, [102, 76, 48, 84, 44, 43, 60], ⟨67, true, (128039/1000000)⟩⟩, ⟨.polynomial 27, [13, 77, 91, 85, 12, 44, 61], ⟨267, true, (51851/500000)⟩⟩, ⟨.polynomial 72, [14, 76, 92, 85, 13, 40, 62], ⟨269, true, (28463/200000)⟩⟩, ⟨.polynomial 30, [33, 6, 92], ⟨25, true, (96623/250000)⟩⟩]
def state58 : List Endpoint := [⟨25, true, (96623/250000)⟩, ⟨269, true, (28463/200000)⟩, ⟨267, true, (51851/500000)⟩, ⟨67, true, (128039/1000000)⟩, ⟨467, true, (132711/1000000)⟩, ⟨356, true, (130269/1000000)⟩, ⟨246, true, (119813/1000000)⟩, ⟨56, true, (28433/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨25, true, (96623/250000)⟩, ⟨269, true, (28463/200000)⟩, ⟨267, true, (51851/500000)⟩, ⟨67, true, (128039/1000000)⟩, ⟨467, true, (132711/1000000)⟩, ⟨356, true, (130269/1000000)⟩, ⟨246, true, (119813/1000000)⟩, ⟨689, true, (154933/1000000)⟩, ⟨136, true, (171369/1000000)⟩, ⟨36, true, (150661/1000000)⟩, ⟨157, true, (48297/500000)⟩, ⟨234, true, (109801/1000000)⟩, ⟨239, true, (144793/1000000)⟩, ⟨123, true, (120657/1000000)⟩, ⟨235, true, (117621/1000000)⟩, ⟨148, true, (402873/1000000)⟩, ⟨378, true, (12981/40000)⟩, ⟨156, false, (5287/10000)⟩, ⟨27, true, (31043/200000)⟩, ⟨137, true, (154653/1000000)⟩, ⟨357, false, (121179/200000)⟩, ⟨127, true, (162927/1000000)⟩, ⟨126, true, (21763/100000)⟩, ⟨26, true, (151327/1000000)⟩, ⟨257, false, (561521/1000000)⟩, ⟨346, true, (178077/1000000)⟩, ⟨69, false, (542439/1000000)⟩, ⟨569, true, (226927/1000000)⟩, ⟨456, true, (21449/200000)⟩, ⟨457, true, (27317/250000)⟩, ⟨567, true, (15969/125000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 20, 25, 29, 30, 31, 32, 33, 34, 36, 40, 41, 42, 43, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 60, [71, 70, 10], ⟨15, true, (141297/500000)⟩⟩, ⟨.polynomial 61, [4, 68, 44], ⟨69, true, (314039/1000000)⟩⟩, ⟨.polynomial 31, [63, 4, 32], ⟨257, true, (162227/500000)⟩⟩, ⟨.polynomial 32, [64, 4, 30], ⟨259, true, (231121/500000)⟩⟩, ⟨.polynomial 34, [29, 61, 8], ⟨347, true, (100947/250000)⟩⟩, ⟨.polynomial 35, [10, 62, 35], ⟨357, true, (351021/1000000)⟩⟩, ⟨.polynomial 37, [57, 10, 55], ⟨146, true, (318711/1000000)⟩⟩, ⟨.polynomial 64, [17, 37, 56], ⟨156, true, (158673/500000)⟩⟩]
def state59 : List Endpoint := [⟨156, true, (158673/500000)⟩, ⟨146, true, (318711/1000000)⟩, ⟨357, true, (351021/1000000)⟩, ⟨347, true, (100947/250000)⟩, ⟨259, true, (231121/500000)⟩, ⟨257, true, (162227/500000)⟩, ⟨69, true, (314039/1000000)⟩, ⟨15, true, (141297/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 70, [24, 28], ⟨358, true, (132317/1000000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (141297/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [52, 16, 82, 33, 81, 7, 39], ⟨567, true, (127763/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [37, 54, 78, 14, 84, 39, 63], ⟨457, true, (13659/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [38, 55, 79, 15, 78, 19], ⟨789, true, (145547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 20, 11, 81, 88, 78, 25], ⟨236, true, (19699/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [52, 21, 12, 82, 87, 67, 66], ⟨456, true, (107259/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 8, 37, 21, 11, 67, 65], ⟨569, true, (227263/1000000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (227263/1000000)⟩, ⟨456, true, (107259/1000000)⟩, ⟨236, true, (19699/200000)⟩, ⟨789, true, (145547/1000000)⟩, ⟨457, true, (13659/125000)⟩, ⟨567, true, (127763/1000000)⟩, ⟨13, true, (141297/500000)⟩, ⟨358, true, (132317/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [52, 8, 38, 77, 57, 55, 85], ⟨69, false, (271217/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [53, 9, 39, 78, 28, 77, 76], ⟨346, true, (35617/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [54, 10, 40, 79, 55, 72], ⟨146, false, (260043/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [43, 8, 21, 80, 84, 10, 35], ⟨368, true, (69303/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [54, 13, 28, 2, 80, 53], ⟨356, false, (362267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,5, true⟩, [55, 72, 40, 16, 35, 85, 57], ⟨257, false, (140337/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 32, 41, 16, 80, 75, 37], ⟨478, true, (108549/500000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 0,2, false⟩, [43, 12, 80, 28, 98, 23, 41], ⟨26, true, (6057/40000)⟩⟩]
def state61 : List Endpoint := [⟨26, true, (6057/40000)⟩, ⟨478, true, (108549/500000)⟩, ⟨257, false, (140337/250000)⟩, ⟨356, false, (362267/1000000)⟩, ⟨368, true, (69303/500000)⟩, ⟨146, false, (260043/500000)⟩, ⟨346, true, (35617/200000)⟩, ⟨69, false, (271217/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [44, 13, 81, 29, 37, 86, 45], ⟨126, true, (54437/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 74, 29, 76, 88, 0], ⟨127, true, (32607/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [7, 75, 30, 77, 86, 59, 5], ⟨357, false, (302863/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 76, 31, 78, 86, 35], ⟨137, true, (77371/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [45, 77, 17, 38, 102, 18, 37], ⟨37, true, (250327/1000000)⟩⟩, ⟨.polynomial 45, [0, 96, 84], ⟨39, true, (436327/1000000)⟩⟩, ⟨.polynomial 47, [91, 31, 14], ⟨259, true, (231289/500000)⟩⟩, ⟨.polynomial 48, [13, 88, 35], ⟨347, true, (100949/250000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (100949/250000)⟩, ⟨259, true, (231289/500000)⟩, ⟨39, true, (436327/1000000)⟩, ⟨37, true, (250327/1000000)⟩, ⟨137, true, (77371/500000)⟩, ⟨357, false, (302863/500000)⟩, ⟨127, true, (32607/200000)⟩, ⟨126, true, (54437/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨347, true, (100949/250000)⟩, ⟨259, true, (231289/500000)⟩, ⟨39, true, (436327/1000000)⟩, ⟨137, true, (77371/500000)⟩, ⟨357, false, (302863/500000)⟩, ⟨127, true, (32607/200000)⟩, ⟨126, true, (54437/250000)⟩, ⟨26, true, (6057/40000)⟩, ⟨478, true, (108549/500000)⟩, ⟨257, false, (140337/250000)⟩, ⟨368, true, (69303/500000)⟩, ⟨346, true, (35617/200000)⟩, ⟨69, false, (271217/500000)⟩, ⟨569, true, (227263/1000000)⟩, ⟨456, true, (107259/1000000)⟩, ⟨236, true, (19699/200000)⟩, ⟨789, true, (145547/1000000)⟩, ⟨457, true, (13659/125000)⟩, ⟨567, true, (127763/1000000)⟩, ⟨13, true, (141297/500000)⟩, ⟨358, true, (132317/1000000)⟩, ⟨146, true, (318711/1000000)⟩, ⟨15, true, (141297/500000)⟩, ⟨689, true, (154933/1000000)⟩, ⟨136, true, (171369/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 31, 39, 40, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 49, [24, 10, 40], ⟨138, true, (16119/40000)⟩⟩, ⟨.polynomial 50, [4, 48, 38], ⟨139, true, (170371/500000)⟩⟩, ⟨.polynomial 51, [51, 12, 38], ⟨378, true, (162303/500000)⟩⟩, ⟨.polynomial 52, [13, 51, 26], ⟨389, true, (386539/1000000)⟩⟩, ⟨.polynomial 54, [47, 12, 42], ⟨148, true, (201549/500000)⟩⟩, ⟨.polynomial 55, [43, 42, 21], ⟨189, true, (331547/1000000)⟩⟩, ⟨.polynomial 3, [72, 26, 71, 63, 39], ⟨235, true, (117647/1000000)⟩⟩, ⟨.polynomial 56, [73, 6, 26, 64, 40], ⟨123, true, (60341/500000)⟩⟩]
def state63 : List Endpoint := [⟨123, true, (60341/500000)⟩, ⟨235, true, (117647/1000000)⟩, ⟨189, true, (331547/1000000)⟩, ⟨148, true, (201549/500000)⟩, ⟨389, true, (386539/1000000)⟩, ⟨378, true, (162303/500000)⟩, ⟨139, true, (170371/500000)⟩, ⟨138, true, (16119/40000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 4, [74, 4, 10, 65, 41], ⟨239, true, (144851/1000000)⟩⟩, ⟨.polynomial 5, [1, 59, 66, 60, 35], ⟨234, true, (27451/250000)⟩⟩, ⟨.polynomial 57, [64, 53, 15, 56, 41], ⟨157, true, (96609/1000000)⟩⟩, ⟨.polynomial 15, [6, 4, 10, 67, 61, 65, 39], ⟨258, true, (201611/1000000)⟩⟩, ⟨.polynomial 16, [51, 5, 60, 66, 10, 65, 41], ⟨136, true, (171389/1000000)⟩⟩, ⟨.polynomial 58, [53, 14, 7, 66, 52, 1, 43], ⟨689, true, (2422/15625)⟩⟩, ⟨.polynomial 20, [70, 1, 28, 6, 67, 65, 41], ⟨246, true, (59911/500000)⟩⟩, ⟨.polynomial 23, [8, 36, 68, 66, 30, 61, 46], ⟨356, true, (65147/500000)⟩⟩]
def state64 : List Endpoint := [⟨356, true, (65147/500000)⟩, ⟨246, true, (59911/500000)⟩, ⟨689, true, (2422/15625)⟩, ⟨136, true, (171389/1000000)⟩, ⟨258, true, (201611/1000000)⟩, ⟨157, true, (96609/1000000)⟩, ⟨234, true, (27451/250000)⟩, ⟨239, true, (144851/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 24, [27, 54, 65, 11, 16, 56, 42], ⟨467, true, (66379/500000)⟩⟩, ⟨.polynomial 26, [82, 58, 39, 66, 36, 35, 44], ⟨67, true, (2561/20000)⟩⟩, ⟨.polynomial 27, [11, 59, 72, 67, 10, 36, 45], ⟨267, true, (10371/100000)⟩⟩, ⟨.polynomial 72, [12, 58, 73, 67, 11, 32, 46], ⟨269, true, (17797/125000)⟩⟩, ⟨.polynomial 60, [83, 82, 9], ⟨15, true, (282609/1000000)⟩⟩, ⟨.polynomial 61, [3, 80, 56], ⟨69, true, (6281/20000)⟩⟩, ⟨.polynomial 63, [7, 3, 5], ⟨247, true, (35629/100000)⟩⟩, ⟨.polynomial 31, [76, 4, 41], ⟨257, true, (324473/1000000)⟩⟩]
def state65 : List Endpoint := [⟨257, true, (324473/1000000)⟩, ⟨247, true, (35629/100000)⟩, ⟨69, true, (6281/20000)⟩, ⟨15, true, (282609/1000000)⟩, ⟨269, true, (17797/125000)⟩, ⟨267, true, (10371/100000)⟩, ⟨67, true, (2561/20000)⟩, ⟨467, true, (66379/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 32, [77, 4, 37], ⟨259, true, (462639/1000000)⟩⟩, ⟨.polynomial 35, [9, 74, 43], ⟨357, true, (351057/1000000)⟩⟩, ⟨.polynomial 37, [69, 9, 67], ⟨146, true, (159379/500000)⟩⟩, ⟨.polynomial 64, [16, 45, 68], ⟨156, true, (79343/250000)⟩⟩, ⟨.polynomial 70, [25, 32], ⟨358, true, (33101/250000)⟩⟩, ⟨.polynomial 43, [8], ⟨13, true, (282609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,7, false⟩, [64, 15, 94, 37, 93, 6, 47], ⟨567, true, (127769/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [43, 66, 90, 13, 89, 17], ⟨789, true, (145561/1000000)⟩⟩]
def state66 : List Endpoint := [⟨789, true, (145561/1000000)⟩, ⟨567, true, (127769/1000000)⟩, ⟨13, true, (282609/1000000)⟩, ⟨358, true, (33101/250000)⟩, ⟨156, true, (79343/250000)⟩, ⟨146, true, (159379/500000)⟩, ⟨357, true, (351057/1000000)⟩, ⟨259, true, (462639/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨789, true, (145561/1000000)⟩, ⟨567, true, (127769/1000000)⟩, ⟨13, true, (282609/1000000)⟩, ⟨358, true, (33101/250000)⟩, ⟨156, true, (79343/250000)⟩, ⟨146, true, (159379/500000)⟩, ⟨357, true, (351057/1000000)⟩, ⟨259, true, (462639/1000000)⟩, ⟨247, true, (35629/100000)⟩, ⟨69, true, (6281/20000)⟩, ⟨15, true, (282609/1000000)⟩, ⟨269, true, (17797/125000)⟩, ⟨267, true, (10371/100000)⟩, ⟨467, true, (66379/500000)⟩, ⟨356, true, (65147/500000)⟩, ⟨246, true, (59911/500000)⟩, ⟨689, true, (2422/15625)⟩, ⟨136, true, (171389/1000000)⟩, ⟨157, true, (96609/1000000)⟩, ⟨234, true, (27451/250000)⟩, ⟨239, true, (144851/1000000)⟩, ⟨123, true, (60341/500000)⟩, ⟨148, true, (201549/500000)⟩, ⟨378, true, (162303/500000)⟩, ⟨137, true, (77371/500000)⟩, ⟨357, false, (302863/500000)⟩, ⟨127, true, (32607/200000)⟩, ⟨126, true, (54437/250000)⟩, ⟨257, false, (140337/250000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 29, 35, 36, 37, 38, 41, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [36, 16, 9, 62, 66, 59, 20], ⟨236, true, (98501/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [36, 6, 28, 16, 8, 47, 45], ⟨569, true, (56857/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 47, 28, 10, 9, 48, 46], ⟨579, true, (6611/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [37, 7, 30, 58, 22, 57, 56], ⟨346, true, (178089/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 4,1, true⟩, [38, 8, 31, 59, 39, 52], ⟨146, false, (259973/500000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [33, 6, 17, 60, 64, 8, 28], ⟨368, true, (2773/20000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [37, 24, 30, 12, 58, 53, 28], ⟨478, true, (217201/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [32, 8, 58, 21, 28, 63, 33], ⟨126, true, (27227/125000)⟩⟩]
def state67 : List Endpoint := [⟨126, true, (27227/125000)⟩, ⟨478, true, (217201/1000000)⟩, ⟨368, true, (2773/20000)⟩, ⟨146, false, (259973/500000)⟩, ⟨346, true, (178089/1000000)⟩, ⟨579, true, (6611/50000)⟩, ⟨569, true, (56857/250000)⟩, ⟨236, true, (98501/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [3, 51, 21, 53, 65, 0], ⟨127, true, (163091/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [4, 52, 22, 54, 62, 26], ⟨137, true, (154787/1000000)⟩⟩, ⟨.polynomial 73, [74, 71, 7], ⟨59, true, (15911/50000)⟩⟩, ⟨.polynomial 47, [66, 22, 9], ⟨259, true, (115701/250000)⟩⟩, ⟨.polynomial 48, [8, 63, 25], ⟨347, true, (403847/1000000)⟩⟩, ⟨.polynomial 49, [30, 7, 55], ⟨138, true, (403039/1000000)⟩⟩, ⟨.polynomial 50, [4, 63, 53], ⟨139, true, (340787/1000000)⟩⟩, ⟨.polynomial 54, [60, 8, 55], ⟨148, true, (403201/1000000)⟩⟩]
def state68 : List Endpoint := [⟨148, true, (403201/1000000)⟩, ⟨139, true, (340787/1000000)⟩, ⟨138, true, (403039/1000000)⟩, ⟨347, true, (403847/1000000)⟩, ⟨259, true, (115701/250000)⟩, ⟨59, true, (15911/50000)⟩, ⟨137, true, (154787/1000000)⟩, ⟨127, true, (163091/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 55, [56, 55, 16], ⟨189, true, (331561/1000000)⟩⟩, ⟨.polynomial 3, [83, 20, 82, 76, 54], ⟨235, true, (58831/500000)⟩⟩, ⟨.polynomial 56, [84, 4, 20, 77, 55], ⟨123, true, (15087/125000)⟩⟩, ⟨.polynomial 5, [0, 71, 78, 72, 49], ⟨234, true, (54903/500000)⟩⟩, ⟨.polynomial 74, [0, 4, 77, 72, 52], ⟨248, true, (124149/1000000)⟩⟩, ⟨.polynomial 57, [77, 66, 12, 69, 56], ⟨157, true, (96617/1000000)⟩⟩, ⟨.polynomial 15, [6, 4, 8, 80, 74, 78, 54], ⟨258, true, (50411/250000)⟩⟩, ⟨.polynomial 16, [64, 5, 73, 79, 8, 78, 56], ⟨136, true, (857/5000)⟩⟩]
def state69 : List Endpoint := [⟨136, true, (857/5000)⟩, ⟨258, true, (50411/250000)⟩, ⟨157, true, (96617/1000000)⟩, ⟨248, true, (124149/1000000)⟩, ⟨234, true, (54903/500000)⟩, ⟨123, true, (15087/125000)⟩, ⟨235, true, (58831/500000)⟩, ⟨189, true, (331561/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨136, true, (857/5000)⟩, ⟨258, true, (50411/250000)⟩, ⟨157, true, (96617/1000000)⟩, ⟨248, true, (124149/1000000)⟩, ⟨234, true, (54903/500000)⟩, ⟨123, true, (15087/125000)⟩, ⟨235, true, (58831/500000)⟩, ⟨189, true, (331561/1000000)⟩, ⟨148, true, (403201/1000000)⟩, ⟨347, true, (403847/1000000)⟩, ⟨259, true, (115701/250000)⟩, ⟨59, true, (15911/50000)⟩, ⟨126, true, (27227/125000)⟩, ⟨368, true, (2773/20000)⟩, ⟨346, true, (178089/1000000)⟩, ⟨569, true, (56857/250000)⟩, ⟨236, true, (98501/1000000)⟩, ⟨567, true, (127769/1000000)⟩, ⟨13, true, (282609/1000000)⟩, ⟨146, true, (159379/500000)⟩, ⟨15, true, (282609/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 16, 18, 20, 22, 23, 25, 26, 29, 34, 53, 54, 55, 58, 59, 62, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 90] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 58, [29, 10, 7, 40, 28, 1, 24], ⟨689, true, (31009/200000)⟩⟩, ⟨.polynomial 23, [7, 20, 41, 39, 17, 35, 26], ⟨356, true, (65153/500000)⟩⟩, ⟨.polynomial 24, [16, 29, 38, 10, 11, 31, 24], ⟨467, true, (132779/1000000)⟩⟩, ⟨.polynomial 26, [49, 33, 23, 39, 21, 20, 26], ⟨67, true, (25611/200000)⟩⟩, ⟨.polynomial 27, [10, 34, 45, 40, 9, 21, 27], ⟨267, true, (20743/200000)⟩⟩, ⟨.polynomial 72, [11, 33, 46, 40, 10, 20, 28], ⟨269, true, (142407/1000000)⟩⟩, ⟨.polynomial 75, [2, 50, 32], ⟨78, true, (62811/200000)⟩⟩, ⟨.polynomial 31, [47, 2, 24], ⟨257, true, (81121/250000)⟩⟩]
def state70 : List Endpoint := [⟨257, true, (81121/250000)⟩, ⟨78, true, (62811/200000)⟩, ⟨269, true, (142407/1000000)⟩, ⟨267, true, (20743/200000)⟩, ⟨67, true, (25611/200000)⟩, ⟨467, true, (132779/1000000)⟩, ⟨356, true, (65153/500000)⟩, ⟨689, true, (31009/200000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 32, [48, 2, 23], ⟨259, true, (92567/200000)⟩⟩, ⟨.polynomial 34, [23, 45, 6], ⟨347, true, (100967/250000)⟩⟩, ⟨.polynomial 35, [8, 46, 27], ⟨357, true, (14043/40000)⟩⟩, ⟨.polynomial 36, [11, 24, 40], ⟨138, true, (8061/20000)⟩⟩, ⟨.polynomial 76, [25, 47, 11], ⟨389, true, (77339/200000)⟩⟩, ⟨.polynomial 37, [45, 10, 43], ⟨146, true, (318779/1000000)⟩⟩, ⟨.polynomial 64, [16, 31, 44], ⟨156, true, (158693/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [39, 0, 27, 55, 19, 54, 53], ⟨346, true, (178091/1000000)⟩⟩]
def state71 : List Endpoint := [⟨346, true, (178091/1000000)⟩, ⟨156, true, (158693/500000)⟩, ⟨146, true, (318779/1000000)⟩, ⟨389, true, (77339/200000)⟩, ⟨138, true, (8061/20000)⟩, ⟨357, true, (14043/40000)⟩, ⟨347, true, (100967/250000)⟩, ⟨259, true, (92567/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨346, true, (178091/1000000)⟩, ⟨156, true, (158693/500000)⟩, ⟨146, true, (318779/1000000)⟩, ⟨389, true, (77339/200000)⟩, ⟨138, true, (8061/20000)⟩, ⟨357, true, (14043/40000)⟩, ⟨347, true, (100967/250000)⟩, ⟨259, true, (92567/200000)⟩, ⟨257, true, (81121/250000)⟩, ⟨78, true, (62811/200000)⟩, ⟨136, true, (857/5000)⟩, ⟨248, true, (124149/1000000)⟩, ⟨148, true, (403201/1000000)⟩, ⟨59, true, (15911/50000)⟩, ⟨126, true, (27227/125000)⟩, ⟨145, false, (153/500)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 19, 24, 27, 28, 37, 40, 43, 44, 47, 48, 49, 53, 54, 56, 57, 58, 59, 61, 63] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 4,8, true⟩, [16, 1, 14, 24, 11, 21, 12], ⟨468, true, (139149/1000000)⟩⟩]
def state72 : List Endpoint := [⟨468, true, (139149/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-15911/50000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-92567/200000),[])]
def factor2 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-403201/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-139149/1000000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-178091/1000000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-100967/250000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-318779/1000000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-62811/200000),[])]
def factor13 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-14043/40000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-81121/250000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation19
def factor19 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
def factor20 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor21 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-77339/200000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5]), ((-8061/20000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-857/5000),[])]
def factor25 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor38 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨59, true, (15911/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((15911/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (92567/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((92567/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (403201/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((403201/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (139149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((139149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (178091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((178091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (100967/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((100967/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (318779/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((318779/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (62811/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((62811/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (14043/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((14043/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (81121/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((81121/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (77339/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((77339/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨138, true, (8061/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,8) false hs (by decide) (by decide +kernel)
    change (((8061/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (857/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((857/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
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
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((146787/1000000),(186753/500000)), ((223371/1000000),(35361/62500)), ((2849/4000),(8567/10000)), ((310681/500000),(8567/10000)), ((2849/4000),(8567/10000)), ((310681/500000),(218167/250000)), ((237949/500000),(315763/500000)), ((59513/200000),(267943/500000)), ((1603/10000),(471007/1000000)), ((25403/50000),(48643/62500)), ((177899/200000),1), ((211413/1000000),(229339/500000)), ((3203/25000),(397563/1000000)), ((850981/1000000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((536009/1000000),(220/251)), ((154927/250000),(220/251)), ((355343/500000),(220/251)), ((536009/1000000),(220/251)), ((427369/1000000),(163041/200000)), ((43301/200000),(112947/200000)), ((4401/31250),(110777/200000)), ((1361/3125),(156699/200000)), ((79179/100000),1), ((31/251),(236647/500000)), ((31/251),(20683/50000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,12,false,(256717/500000)⟩, ⟨1,4,true,(29317/50000)⟩, ⟨1,12,false,(20683/50000)⟩, ⟨2,4,true,(355343/500000)⟩, ⟨3,3,true,(21441/40000)⟩, ⟨4,11,false,(236647/500000)⟩, ⟨5,3,true,(154927/250000)⟩, ⟨6,6,false,(163041/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((536009/1000000),(220/251)), ((154927/250000),(220/251)), ((355343/500000),(220/251)), ((536009/1000000),(220/251)), ((427369/1000000),(325203/500000)), ((43301/200000),(139429/250000)), ((29679/200000),(243431/500000)), ((10939/25000),(156699/200000)), ((79179/100000),1), ((31/251),(236647/500000)), ((31/251),(20683/50000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨7,6,false,(150577/200000)⟩, ⟨8,8,false,(526119/1000000)⟩, ⟨9,7,false,(139429/250000)⟩, ⟨10,8,true,(29679/200000)⟩, ⟨11,6,false,(325203/500000)⟩, ⟨12,9,true,(10939/25000)⟩, ⟨13,8,false,(26271/50000)⟩, ⟨14,8,false,(243431/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(434749/1000000)), ((31/251),(31657/55000)), ((355343/500000),(220/251)), ((154927/250000),(220/251)), ((355343/500000),(220/251)), ((154927/250000),(220/251)), ((467413/1000000),(325203/500000)), ((43301/200000),(54313/100000)), ((29679/200000),(243431/500000)), ((48177/100000),(156699/200000)), ((857557/1000000),1), ((33169/200000),(236647/500000)), ((31/251),(20683/50000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨15,5,true,(154927/250000)⟩, ⟨16,2,true,(355343/500000)⟩, ⟨17,6,true,(467413/1000000)⟩, ⟨18,9,true,(48177/100000)⟩, ⟨19,7,false,(54313/100000)⟩, ⟨20,0,false,(434749/1000000)⟩, ⟨21,10,true,(857557/1000000)⟩, ⟨22,11,true,(33169/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((134423/1000000),(434749/1000000)), ((184653/1000000),(31657/55000)), ((355343/500000),(430199/500000)), ((154927/250000),(220/251)), ((355343/500000),(220/251)), ((154927/250000),(220/251)), ((467413/1000000),(646017/1000000)), ((146869/500000),(54313/100000)), ((156587/1000000),(243431/500000)), ((49573/100000),(156699/200000)), ((857557/1000000),1), ((42063/200000),(236647/500000)), ((31/251),(20683/50000)), ((163501/200000),1)]
def cutGroup3 : List Cut := [⟨23,11,true,(42063/200000)⟩, ⟨24,7,true,(146869/500000)⟩, ⟨10,8,true,(156587/1000000)⟩, ⟨11,1,true,(184653/1000000)⟩, ⟨11,6,false,(646017/1000000)⟩, ⟨25,9,true,(49573/100000)⟩, ⟨26,0,true,(134423/1000000)⟩, ⟨27,2,false,(430199/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134423/1000000),(434749/1000000)), ((184653/1000000),(283821/500000)), ((355343/500000),(430199/500000)), ((154927/250000),(430199/500000)), ((355343/500000),(430199/500000)), ((154927/250000),(174759/200000)), ((94349/200000),(646017/1000000)), ((146869/500000),(16953/31250)), ((156587/1000000),(243431/500000)), ((49573/100000),(156699/200000)), ((857557/1000000),1), ((42063/200000),(236647/500000)), ((62891/500000),(20683/50000)), ((163501/200000),1)]
def cutGroup4 : List Cut := [⟨28,4,false,(430199/500000)⟩, ⟨29,3,false,(174759/200000)⟩, ⟨30,5,false,(174759/200000)⟩, ⟨31,12,true,(62891/500000)⟩, ⟨32,3,false,(430199/500000)⟩, ⟨33,1,false,(283821/500000)⟩, ⟨17,6,true,(94349/200000)⟩, ⟨19,7,false,(16953/31250)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((1101/8000),(186753/500000)), ((184653/1000000),(283821/500000)), ((355343/500000),(428471/500000)), ((154927/250000),(430199/500000)), ((2849/4000),(430199/500000)), ((154927/250000),(174759/200000)), ((94349/200000),(646017/1000000)), ((146869/500000),(16953/31250)), ((156587/1000000),(243431/500000)), ((49573/100000),(156699/200000)), ((177899/200000),1), ((42063/200000),(236647/500000)), ((126329/1000000),(397563/1000000)), ((13137/15625),1)]
def cutGroup5 : List Cut := [⟨34,0,true,(1101/8000)⟩, ⟨20,0,false,(186753/500000)⟩, ⟨20,13,true,(13137/15625)⟩, ⟨35,12,true,(126329/1000000)⟩, ⟨1,12,false,(397563/1000000)⟩, ⟨2,4,true,(2849/4000)⟩, ⟨21,2,false,(428471/500000)⟩, ⟨21,10,true,(177899/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((1101/8000),(186753/500000)), ((184653/1000000),(283821/500000)), ((355343/500000),(428471/500000)), ((310681/500000),(430199/500000)), ((2849/4000),(430199/500000)), ((154927/250000),(873309/1000000)), ((94349/200000),(646017/1000000)), ((59513/200000),(267943/500000)), ((156587/1000000),(243431/500000)), ((49573/100000),(156699/200000)), ((177899/200000),1), ((211413/1000000),(229339/500000)), ((126329/1000000),(397563/1000000)), ((850981/1000000),1)]
def cutGroup6 : List Cut := [⟨23,11,true,(211413/1000000)⟩, ⟨3,3,true,(620807/1000000)⟩, ⟨4,11,false,(229339/500000)⟩, ⟨5,3,true,(310681/500000)⟩, ⟨36,5,false,(873309/1000000)⟩, ⟨37,7,false,(267943/500000)⟩, ⟨37,13,true,(850981/1000000)⟩, ⟨24,7,true,(59513/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((1101/8000),(186753/500000)), ((223371/1000000),(283821/500000)), ((2849/4000),(428471/500000)), ((310681/500000),(430199/500000)), ((2849/4000),(430199/500000)), ((310681/500000),(873309/1000000)), ((94349/200000),(315763/500000)), ((59513/200000),(267943/500000)), ((1603/10000),(471007/1000000)), ((25403/50000),(48643/62500)), ((177899/200000),1), ((211413/1000000),(229339/500000)), ((126329/1000000),(397563/1000000)), ((850981/1000000),1)]
def cutGroup7 : List Cut := [⟨38,9,false,(48643/62500)⟩, ⟨10,8,true,(1603/10000)⟩, ⟨11,1,true,(223371/1000000)⟩, ⟨11,6,false,(315763/500000)⟩, ⟨14,8,false,(471007/1000000)⟩, ⟨25,9,true,(25403/50000)⟩, ⟨15,5,true,(310681/500000)⟩, ⟨16,2,true,(2849/4000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((146787/1000000),(186753/500000)), ((223371/1000000),(35361/62500)), ((2849/4000),(8567/10000)), ((310681/500000),(8567/10000)), ((2849/4000),(8567/10000)), ((310681/500000),(218167/250000)), ((94349/200000),(315763/500000)), ((59513/200000),(267943/500000)), ((1603/10000),(471007/1000000)), ((25403/50000),(48643/62500)), ((177899/200000),1), ((211413/1000000),(229339/500000)), ((3203/25000),(397563/1000000)), ((850981/1000000),1)]
def cutGroup8 : List Cut := [⟨16,4,false,(428471/500000)⟩, ⟨26,0,true,(146787/1000000)⟩, ⟨27,2,false,(8567/10000)⟩, ⟨28,4,false,(8567/10000)⟩, ⟨30,5,false,(218167/250000)⟩, ⟨31,12,true,(3203/25000)⟩, ⟨32,3,false,(8567/10000)⟩, ⟨33,1,false,(35361/62500)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨17,6,true,(237949/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,4,0) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-14086512961/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1557090983/10000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-16267311761/100000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-39784251013/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-9121218427/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-37193237/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-11240185117/125000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((4149860963/62500000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1100346897/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((7964739731/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-184504073737/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-20181/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-241243/1000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-68051268209/500000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((15353797213/1000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-62979781529/500000000000))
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
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-84943743343/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb18 := (Bracket.fact (7,4,0) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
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

def seeds : List Endpoint := [⟨169, false, (367849448299/1000000000000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨148, false, (4044072149/6250000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨139, false, (285704857703/500000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨136, false, (82881494353/250000000000)⟩, ⟨359, false, (36429/50000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨259, false, (36429/50000)⟩, ⟨257, false, (9873416533/15625000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨249, false, (8582305317/10000000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨69, false, (259754257839/500000000000)⟩, ⟨18, false, (725881/1000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨58, false, (1614366263/2000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨25, false, (84304732443/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (10203138871/25000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (123468713/1250000000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (314687/1000000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (2849/4000)⟩, ⟨349, true, (203617930947/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (1433/10000)⟩, ⟨128, true, (160379543383/500000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (23784820191/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (73237/500000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (3686067959/31250000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨39, true, (38793515747/100000000000)⟩, ⟨13, true, (44133859/250000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (295132081773/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (367849448299/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((367849448299/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (6896701851/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((6896701851/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (4044072149/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((4044072149/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (27783879007/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((27783879007/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (285704857703/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((285704857703/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (231121449/400000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((231121449/400000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,6) false (82881494353/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 false
              [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5])] ((82881494353/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (36429/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((36429/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (8567/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((8567/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (742725337/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((742725337/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (107661849/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((107661849/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (230627416947/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((230627416947/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (36429/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((36429/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,7) true (9873416533/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
              [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((9873416533/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51228504077/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51228504077/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (8582305317/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((8582305317/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (27159412871/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((27159412871/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (10561663961/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((10561663961/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (259754257839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((259754257839/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (725881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((725881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (31081696377/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((31081696377/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (1614366263/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((1614366263/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (1116182131/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1116182131/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (541084518369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((541084518369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (84304732443/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((84304732443/125000000000))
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
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (10203138871/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-10203138871/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (123468713/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-123468713/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (17338151/125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-17338151/125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (314687/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-314687/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (2849/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-2849/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (203617930947/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-203617930947/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (1433/10000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-1433/10000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (160379543383/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-160379543383/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (23784820191/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-23784820191/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (462473523/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-462473523/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (73237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-73237/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (3686067959/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-3686067959/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (1062708501/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-1062708501/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (38793515747/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-38793515747/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (44133859/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-44133859/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (2849/4000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-2849/4000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (295132081773/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-295132081773/1000000000000))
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
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,1,6⟩
def clause : Clause := [[(-1,[235, 156]), (1,[125, 356]), (-1,[256, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 3 4 1 6
def clause : Clause := [[(-1,[134, 256]), (-1,[146, 235]), (-1,[136, 245]), (1,[346, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(1,[136, 259]), (-1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 6 7 8
def clause : Clause := [[(-1,[367, 258]), (-1,[678, 235]), (-1,[378, 256]), (1,[368, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 6 9
def clause : Clause := [[(-1,[146, 259]), (-1,[169, 245]), (1,[469, 125]), (-1,[149, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 1 6 8 9
def clause : Clause := [[(-1,[168, 259]), (1,[689, 125]), (-1,[189, 256]), (-1,[169, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 4 5 1 6 8
def clause : Clause := [[(-1,[156, 348]), (-1,[168, 345]), (1,[568, 134]), (-1,[158, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 1 6 7 9
def clause : Clause := [[(-1,[167, 359]), (-1,[679, 135]), (-1,[179, 356]), (1,[169, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (-1,[256, 134]), (1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 5 6
def clause : Clause := [[(-1,[25, 369]), (-1,[256, 39]), (-1,[56, 239]), (1,[26, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 5 1 6
def clause : Clause := [[(-1,[125, 369]), (-1,[156, 239]), (1,[126, 359]), (-1,[256, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 5 6
def clause : Clause := [[(-1,[235, 146]), (1,[356, 124]), (-1,[256, 134]), (-1,[236, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(-1,[147, 689]), (-1,[178, 469]), (1,[478, 169]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(-1,[356]), (-1,[367]), (1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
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
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨3,0,2,1,8⟩
def clause : Clause := [[(-1,[23, 138]), (-1,[13, 238]), (1,[38, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,2,7,8⟩
def clause : Clause := [[(-1,[23, 378]), (-1,[37, 238]), (1,[38, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 7 2 5 1 6
def clause : Clause := [[(-1,[125, 367]), (-1,[156, 237]), (1,[126, 357]), (-1,[256, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 6 7 2 3 5 1
def clause : Clause := [[(-1,[235, 167]), (1,[135, 267]), (-1,[125, 367]), (-1,[123, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,7) 6
def clause : Clause := [[(1,[257]), (-1,[256]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (-1,[146, 237]), (1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (1,[134, 269]), (-1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (3,6,7,8)
def clause : Clause := [[(-1,[367]), (1,[378]), (-1,[368]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C95

namespace C96
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,3,4,6⟩
def clause : Clause := [[(-1,[13, 146]), (-1,[14, 136]), (1,[16, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(-1,[356, 167]), (1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,3,7,8,9⟩
def clause : Clause := [[(1,[367, 689]), (-1,[368, 679]), (-1,[369, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (1,[567, 179]), (-1,[579, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(1,[136, 257]), (-1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(-1,[678, 259]), (-1,[789, 256]), (1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (5,1,6,9)
def clause : Clause := [[(1,[156]), (-1,[569]), (1,[159]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(-1,[123, 146]), (-1,[124, 136]), (1,[126, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,3,5,1⟩
def clause : Clause := [[(-1,[236, 156]), (-1,[256, 136]), (1,[126, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(-1,[236, 167]), (-1,[126, 367]), (1,[267, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(-1,[236, 679]), (-1,[267, 369]), (1,[269, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(1,[246, 156]), (-1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(-1,[356, 679]), (1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,3,1,7,9⟩
def clause : Clause := [[(-1,[136, 679]), (1,[367, 169]), (-1,[369, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [[(-1,[456, 169]), (-1,[146, 569]), (1,[469, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(-1,[156, 679]), (1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(-1,[237, 167]), (-1,[127, 367]), (1,[267, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨7,2,5,1,6⟩
def clause : Clause := [[(-1,[257, 167]), (1,[127, 567]), (-1,[267, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(1,[347, 567]), (-1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (-1,[147, 567]), (1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 2 3 5 1 6 7
def clause : Clause := [[(1,[156, 237]), (-1,[167, 235]), (-1,[567, 123]), (-1,[157, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 2 1 3 4 6 7
def clause : Clause := [[(-1,[346, 127]), (-1,[467, 123]), (-1,[367, 124]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(-1,[245, 367]), (-1,[456, 237]), (-1,[256, 347]), (1,[246, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C48.terms (by simpa [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [74, 71, 31], ⟨18, true, (151977/500000)⟩⟩, ⟨.polynomial 1, [85, 64, 83, 69, 25], ⟨123, true, (23179/200000)⟩⟩, ⟨.polynomial 2, [67, 62, 66, 64, 16], ⟨246, true, (24933/250000)⟩⟩, ⟨.polynomial 3, [87, 56, 84, 69, 25], ⟨235, true, (167733/1000000)⟩⟩, ⟨.polynomial 4, [88, 49, 83, 70, 26], ⟨239, true, (69461/500000)⟩⟩, ⟨.polynomial 5, [3, 61, 71, 62, 10], ⟨234, true, (32589/250000)⟩⟩, ⟨.polynomial 6, [64, 57, 62, 60, 16], ⟨358, true, (4933/40000)⟩⟩, ⟨.polynomial 7, [3, 43, 69, 61, 21], ⟨356, true, (137907/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (137907/1000000)⟩, ⟨358, true, (4933/40000)⟩, ⟨234, true, (32589/250000)⟩, ⟨239, true, (69461/500000)⟩, ⟨235, true, (167733/1000000)⟩, ⟨246, true, (24933/250000)⟩, ⟨123, true, (23179/200000)⟩, ⟨18, true, (151977/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [72, 37, 67, 46, 10], ⟨127, true, (2917/20000)⟩⟩, ⟨.polynomial 9, [66, 42, 59, 53, 17], ⟨149, true, (120509/1000000)⟩⟩, ⟨.polynomial 10, [67, 39, 61, 48, 12], ⟨137, true, (17481/125000)⟩⟩, ⟨.polynomial 11, [3, 41, 59, 47, 17], ⟨569, true, (97161/500000)⟩⟩, ⟨.polynomial 12, [83, 39, 81, 43, 31], ⟨689, true, (6233/50000)⟩⟩, ⟨.polynomial 13, [83, 0, 82, 38, 31], ⟨789, true, (18319/125000)⟩⟩, ⟨.polynomial 14, [44, 8, 62, 78, 64, 11, 29], ⟨136, true, (75001/500000)⟩⟩, ⟨.polynomial 15, [72, 77, 54, 11, 0, 80, 29], ⟨346, true, (169691/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (169691/1000000)⟩, ⟨136, true, (75001/500000)⟩, ⟨789, true, (18319/125000)⟩, ⟨689, true, (6233/50000)⟩, ⟨569, true, (97161/500000)⟩, ⟨137, true, (17481/125000)⟩, ⟨149, true, (120509/1000000)⟩, ⟨127, true, (2917/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [46, 12, 64, 79, 66, 78, 28], ⟨136, true, (18843/100000)⟩⟩, ⟨.polynomial 16, [47, 13, 65, 80, 67, 79, 23], ⟨259, true, (51763/125000)⟩⟩, ⟨.polynomial 17, [67, 79, 44, 14, 65, 80, 31], ⟨368, true, (11719/125000)⟩⟩, ⟨.polynomial 18, [58, 1, 49, 84, 9, 81, 33], ⟨469, true, (54399/250000)⟩⟩, ⟨.polynomial 19, [51, 2, 47, 82, 50, 81, 34], ⟨689, true, (143409/1000000)⟩⟩, ⟨.polynomial 20, [57, 77, 52, 79, 55, 5, 31], ⟨568, true, (63003/500000)⟩⟩, ⟨.polynomial 21, [54, 74, 47, 76, 50, 14, 22], ⟨357, true, (9203/31250)⟩⟩, ⟨.polynomial 22, [101, 6, 66, 103, 100, 77, 33], ⟨56, true, (2873/20000)⟩⟩]
def state2 : List Endpoint := [⟨56, true, (2873/20000)⟩, ⟨357, true, (9203/31250)⟩, ⟨568, true, (63003/500000)⟩, ⟨689, true, (143409/1000000)⟩, ⟨469, true, (54399/250000)⟩, ⟨368, true, (11719/125000)⟩, ⟨259, true, (51763/125000)⟩, ⟨136, true, (18843/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [102, 13, 66, 104, 99, 81, 32], ⟨47, true, (129197/1000000)⟩⟩, ⟨.polynomial 24, [90, 8, 68, 23, 87, 82, 33], ⟨246, true, (32347/250000)⟩⟩, ⟨.polynomial 25, [109, 74, 88, 105, 2, 21, 33], ⟨26, true, (5729/50000)⟩⟩, ⟨.polynomial 26, [58, 106, 98, 77, 26, 75, 30], ⟨16, true, (162491/1000000)⟩⟩, ⟨.polynomial 27, [91, 76, 64, 23, 90, 78, 35], ⟨126, true, (177397/1000000)⟩⟩, ⟨.polynomial 28, [68, 75, 61, 84, 67, 77, 33], ⟨467, true, (15853/125000)⟩⟩, ⟨.polynomial 29, [26, 69, 92, 87, 97, 74, 46], ⟨356, true, (142951/1000000)⟩⟩, ⟨.polynomial 30, [0, 60, 80, 65, 8, 62, 36], ⟨567, true, (68049/500000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (68049/500000)⟩, ⟨356, true, (142951/1000000)⟩, ⟨467, true, (15853/125000)⟩, ⟨126, true, (177397/1000000)⟩, ⟨16, true, (162491/1000000)⟩, ⟨26, true, (5729/50000)⟩, ⟨246, true, (32347/250000)⟩, ⟨47, true, (129197/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨567, true, (68049/500000)⟩, ⟨356, true, (142951/1000000)⟩, ⟨467, true, (15853/125000)⟩, ⟨126, true, (177397/1000000)⟩, ⟨16, true, (162491/1000000)⟩, ⟨26, true, (5729/50000)⟩, ⟨246, true, (32347/250000)⟩, ⟨47, true, (129197/1000000)⟩, ⟨56, true, (2873/20000)⟩, ⟨568, true, (63003/500000)⟩, ⟨689, true, (143409/1000000)⟩, ⟨469, true, (54399/250000)⟩, ⟨368, true, (11719/125000)⟩, ⟨136, true, (18843/100000)⟩, ⟨346, true, (169691/1000000)⟩, ⟨789, true, (18319/125000)⟩, ⟨569, true, (97161/500000)⟩, ⟨137, true, (17481/125000)⟩, ⟨127, true, (2917/20000)⟩, ⟨358, true, (4933/40000)⟩, ⟨234, true, (32589/250000)⟩, ⟨235, true, (167733/1000000)⟩, ⟨123, true, (23179/200000)⟩, ⟨169, false, (367849448299/1000000000000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨148, false, (4044072149/6250000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨259, false, (36429/50000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨18, false, (725881/1000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨58, false, (1614366263/2000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨25, false, (84304732443/125000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (10203138871/25000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (2849/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨13, true, (44133859/250000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 18, 20, 21, 23, 25, 26, 28, 30, 32, 33, 34, 35, 37, 40, 41, 42, 43, 44, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 76, 78, 80, 81, 86, 88, 89, 90, 94, 95, 96, 97, 98, 101, 102, 103, 104, 105, 107, 108, 110, 112, 113, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [78, 48, 75, 59, 77, 0, 28], ⟨67, true, (135651/1000000)⟩⟩, ⟨.polynomial 32, [22, 47, 66, 59, 23, 17, 29], ⟨269, true, (156251/1000000)⟩⟩, ⟨.polynomial 33, [55, 12, 47, 13, 54, 44, 25], ⟨478, true, (80903/500000)⟩⟩, ⟨.polynomial 34, [10, 76, 56], ⟨14, true, (315197/1000000)⟩⟩, ⟨.polynomial 35, [8, 75, 51], ⟨18, true, (348491/1000000)⟩⟩, ⟨.polynomial 36, [75, 40, 20], ⟨78, false, (302691/500000)⟩⟩, ⟨.polynomial 37, [70, 4, 22], ⟨259, true, (443573/1000000)⟩⟩, ⟨.polynomial 38, [37, 21, 20], ⟨146, false, (251587/500000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (251587/500000)⟩, ⟨259, true, (443573/1000000)⟩, ⟨78, false, (302691/500000)⟩, ⟨18, true, (348491/1000000)⟩, ⟨14, true, (315197/1000000)⟩, ⟨478, true, (80903/500000)⟩, ⟨269, true, (156251/1000000)⟩, ⟨67, true, (135651/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [22, 67, 10], ⟨347, true, (77903/200000)⟩⟩, ⟨.polynomial 40, [10, 68, 9], ⟨357, true, (372049/1000000)⟩⟩, ⟨.polynomial 41, [11, 68, 26], ⟨359, true, (430273/1000000)⟩⟩, ⟨.polynomial 42, [24, 23, 58], ⟨138, true, (187591/500000)⟩⟩, ⟨.polynomial 43, [65, 14, 60], ⟨146, true, (39103/125000)⟩⟩, ⟨.polynomial 44, [66, 10, 58], ⟨148, true, (173903/500000)⟩⟩, ⟨.polynomial 45, [65, 14, 62], ⟨156, true, (161049/500000)⟩⟩, ⟨.polynomial 46, [4, 41], ⟨589, true, (39311/200000)⟩⟩]
def state5 : List Endpoint := [⟨589, true, (39311/200000)⟩, ⟨156, true, (161049/500000)⟩, ⟨148, true, (173903/500000)⟩, ⟨146, true, (39103/125000)⟩, ⟨138, true, (187591/500000)⟩, ⟨359, true, (430273/1000000)⟩, ⟨357, true, (372049/1000000)⟩, ⟨347, true, (77903/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [62, 8], ⟨149, true, (14177/100000)⟩⟩, ⟨.polynomial 48, [37], ⟨123, true, (32589/250000)⟩⟩, ⟨.polynomial 49, [93], ⟨13, true, (279/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,9, false⟩, [60, 83, 27, 24, 59, 56], ⟨69, false, (518759/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 29, 91, 28, 99, 41, 88], ⟨236, true, (10161/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [57, 68, 92, 25, 97, 77, 76], ⟨456, true, (114171/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 64, 92, 21, 98, 0, 76], ⟨457, true, (59113/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [3, 65, 93, 22, 92, 33], ⟨789, true, (1201/8000)⟩⟩]
def state6 : List Endpoint := [⟨789, true, (1201/8000)⟩, ⟨457, true, (59113/500000)⟩, ⟨456, true, (114171/1000000)⟩, ⟨236, true, (10161/100000)⟩, ⟨69, false, (518759/1000000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (32589/250000)⟩, ⟨149, true, (14177/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [18, 67, 95, 23, 100, 1, 79], ⟨456, true, (115239/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [59, 12, 28, 31, 93, 86, 13], ⟨368, true, (13501/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 13, 29, 32, 19, 80, 75], ⟨569, true, (43837/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [60, 12, 30, 91, 67, 64, 99], ⟨69, false, (508897/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [61, 13, 31, 92, 48, 91, 90], ⟨346, true, (197109/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,5, false⟩, [62, 14, 32, 93, 50, 89], ⟨356, true, (146727/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 1,9, false⟩, [62, 3, 28, 94, 61, 54], ⟨169, false, (18131/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [61, 18, 44, 2, 52, 98, 64], ⟨256, false, (241243/1000000)⟩⟩]
def state7 : List Endpoint := [⟨256, false, (241243/1000000)⟩, ⟨169, false, (18131/50000)⟩, ⟨356, true, (146727/1000000)⟩, ⟨346, true, (197109/1000000)⟩, ⟨69, false, (508897/1000000)⟩, ⟨569, true, (43837/200000)⟩, ⟨368, true, (13501/100000)⟩, ⟨456, true, (115239/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [62, 19, 45, 3, 95, 60], ⟨356, false, (32677/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [63, 20, 46, 4, 63], ⟨146, false, (118939/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [64, 87, 51, 25, 97, 62], ⟨357, false, (601827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [65, 88, 52, 26, 64, 62], ⟨378, false, (225873/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [66, 89, 53, 27, 96, 92], ⟨157, true, (24857/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [65, 22, 50, 7, 115, 18], ⟨36, true, (102221/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [66, 23, 51, 8, 66], ⟨156, false, (521543/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [67, 2, 56, 29, 100, 94, 25], ⟨478, true, (203657/1000000)⟩⟩]
def state8 : List Endpoint := [⟨478, true, (203657/1000000)⟩, ⟨156, false, (521543/1000000)⟩, ⟨36, true, (102221/500000)⟩, ⟨157, true, (24857/250000)⟩, ⟨378, false, (225873/500000)⟩, ⟨357, false, (601827/1000000)⟩, ⟨146, false, (118939/250000)⟩, ⟨356, false, (32677/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨478, true, (203657/1000000)⟩, ⟨156, false, (521543/1000000)⟩, ⟨36, true, (102221/500000)⟩, ⟨157, true, (24857/250000)⟩, ⟨378, false, (225873/500000)⟩, ⟨357, false, (601827/1000000)⟩, ⟨146, false, (118939/250000)⟩, ⟨356, false, (32677/100000)⟩, ⟨256, false, (241243/1000000)⟩, ⟨169, false, (18131/50000)⟩, ⟨356, true, (146727/1000000)⟩, ⟨346, true, (197109/1000000)⟩, ⟨69, false, (508897/1000000)⟩, ⟨569, true, (43837/200000)⟩, ⟨368, true, (13501/100000)⟩, ⟨456, true, (115239/1000000)⟩, ⟨789, true, (1201/8000)⟩, ⟨457, true, (59113/500000)⟩, ⟨236, true, (10161/100000)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (32589/250000)⟩, ⟨149, true, (14177/100000)⟩, ⟨589, true, (39311/200000)⟩, ⟨156, true, (161049/500000)⟩, ⟨146, true, (39103/125000)⟩, ⟨18, true, (348491/1000000)⟩, ⟨14, true, (315197/1000000)⟩, ⟨269, true, (156251/1000000)⟩, ⟨567, true, (68049/500000)⟩, ⟨467, true, (15853/125000)⟩, ⟨47, true, (129197/1000000)⟩, ⟨568, true, (63003/500000)⟩, ⟨689, true, (143409/1000000)⟩, ⟨469, true, (54399/250000)⟩, ⟨136, true, (18843/100000)⟩, ⟨127, true, (2917/20000)⟩, ⟨358, true, (4933/40000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨148, false, (4044072149/6250000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨259, false, (36429/50000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (10203138871/25000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (2849/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 27, 35, 36, 38, 40, 42, 47, 49, 50, 51, 53, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [5, 28, 67, 10, 20, 73, 35], ⟨126, true, (221233/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [5, 54, 15, 68, 20, 82, 26], ⟨16, true, (11493/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [8, 60, 31, 63, 28, 0], ⟨17, true, (2439/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [9, 61, 32, 64, 78, 49, 11], ⟨257, false, (510203/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [10, 62, 33, 65, 78, 3], ⟨127, true, (44727/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [11, 63, 34, 66, 76, 46, 12], ⟨357, false, (8713/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 64, 35, 67, 76, 40], ⟨137, true, (34499/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [8, 65, 35, 10, 91, 26, 9], ⟨37, true, (19653/62500)⟩⟩]
def state9 : List Endpoint := [⟨37, true, (19653/62500)⟩, ⟨137, true, (34499/200000)⟩, ⟨357, false, (8713/15625)⟩, ⟨127, true, (44727/250000)⟩, ⟨257, false, (510203/1000000)⟩, ⟨17, true, (2439/25000)⟩, ⟨16, true, (11493/62500)⟩, ⟨126, true, (221233/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [17, 60, 62, 66, 32, 41], ⟨467, true, (27207/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,6, true⟩, [18, 61, 63, 67, 32, 22], ⟨567, true, (138821/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [19, 62, 64, 68, 70, 41, 32], ⟨578, true, (216453/1000000)⟩⟩, ⟨.polynomial 50, [3, 89, 76], ⟨39, true, (15639/31250)⟩⟩, ⟨.polynomial 51, [42, 9, 73], ⟨14, true, (319757/1000000)⟩⟩, ⟨.polynomial 52, [95, 10, 16], ⟨15, true, (72497/250000)⟩⟩, ⟨.polynomial 0, [12, 93, 71], ⟨18, true, (11559/31250)⟩⟩, ⟨.polynomial 53, [87, 42, 28], ⟨259, true, (117109/250000)⟩⟩]
def state10 : List Endpoint := [⟨259, true, (117109/250000)⟩, ⟨18, true, (11559/31250)⟩, ⟨15, true, (72497/250000)⟩, ⟨14, true, (319757/1000000)⟩, ⟨39, true, (15639/31250)⟩, ⟨578, true, (216453/1000000)⟩, ⟨567, true, (138821/1000000)⟩, ⟨467, true, (27207/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [27, 50, 40], ⟨134, true, (698363/1000000)⟩⟩, ⟨.polynomial 55, [28, 84, 8], ⟨347, true, (13317/31250)⟩⟩, ⟨.polynomial 56, [28, 85, 8], ⟨357, true, (94637/250000)⟩⟩, ⟨.polynomial 57, [29, 85, 32], ⟨359, true, (14341/31250)⟩⟩, ⟨.polynomial 58, [54, 34, 77], ⟨138, true, (10411/25000)⟩⟩, ⟨.polynomial 59, [14, 86, 75], ⟨139, true, (71699/200000)⟩⟩, ⟨.polynomial 60, [89, 36, 75], ⟨378, true, (32101/100000)⟩⟩, ⟨.polynomial 61, [37, 89, 55], ⟨389, true, (371419/1000000)⟩⟩]
def state11 : List Endpoint := [⟨389, true, (371419/1000000)⟩, ⟨378, true, (32101/100000)⟩, ⟨139, true, (71699/200000)⟩, ⟨138, true, (10411/25000)⟩, ⟨359, true, (14341/31250)⟩, ⟨357, true, (94637/250000)⟩, ⟨347, true, (13317/31250)⟩, ⟨134, true, (698363/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [85, 15, 82], ⟨146, true, (64407/200000)⟩⟩, ⟨.polynomial 63, [86, 25, 80], ⟨148, true, (389657/1000000)⟩⟩, ⟨.polynomial 64, [29, 16, 84], ⟨156, true, (331249/1000000)⟩⟩, ⟨.polynomial 65, [30, 16, 82], ⟨158, true, (408881/1000000)⟩⟩, ⟨.polynomial 66, [83, 82, 44], ⟨189, true, (2689/8000)⟩⟩, ⟨.polynomial 3, [114, 65, 113, 105, 79], ⟨235, true, (174049/1000000)⟩⟩, ⟨.polynomial 67, [115, 9, 49, 106, 80], ⟨123, true, (144859/1000000)⟩⟩, ⟨.polynomial 68, [116, 8, 23, 107, 81], ⟨237, true, (26473/200000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (26473/200000)⟩, ⟨123, true, (144859/1000000)⟩, ⟨235, true, (174049/1000000)⟩, ⟨189, true, (2689/8000)⟩, ⟨158, true, (408881/1000000)⟩, ⟨156, true, (331249/1000000)⟩, ⟨148, true, (389657/1000000)⟩, ⟨146, true, (64407/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (26473/200000)⟩, ⟨123, true, (144859/1000000)⟩, ⟨235, true, (174049/1000000)⟩, ⟨189, true, (2689/8000)⟩, ⟨158, true, (408881/1000000)⟩, ⟨156, true, (331249/1000000)⟩, ⟨148, true, (389657/1000000)⟩, ⟨146, true, (64407/200000)⟩, ⟨389, true, (371419/1000000)⟩, ⟨378, true, (32101/100000)⟩, ⟨139, true, (71699/200000)⟩, ⟨138, true, (10411/25000)⟩, ⟨359, true, (14341/31250)⟩, ⟨357, true, (94637/250000)⟩, ⟨347, true, (13317/31250)⟩, ⟨134, true, (698363/1000000)⟩, ⟨259, true, (117109/250000)⟩, ⟨18, true, (11559/31250)⟩, ⟨15, true, (72497/250000)⟩, ⟨14, true, (319757/1000000)⟩, ⟨39, true, (15639/31250)⟩, ⟨137, true, (34499/200000)⟩, ⟨357, false, (8713/15625)⟩, ⟨127, true, (44727/250000)⟩, ⟨257, false, (510203/1000000)⟩, ⟨146, false, (118939/250000)⟩, ⟨169, false, (18131/50000)⟩, ⟨346, true, (197109/1000000)⟩, ⟨69, false, (508897/1000000)⟩, ⟨456, true, (115239/1000000)⟩, ⟨457, true, (59113/500000)⟩, ⟨236, true, (10161/100000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (14177/100000)⟩, ⟨136, true, (18843/100000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨148, false, (4044072149/6250000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨259, false, (36429/50000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (2849/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 38, 41, 43, 44, 47, 49, 50, 51, 53, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 4, [79, 8, 20, 71, 48], ⟨239, true, (181609/1000000)⟩⟩, ⟨.polynomial 5, [2, 67, 72, 16, 39], ⟨234, true, (3393/25000)⟩⟩, ⟨.polynomial 6, [69, 13, 68, 67, 43], ⟨358, true, (9137/62500)⟩⟩, ⟨.polynomial 69, [22, 56, 20, 61, 39], ⟨17, true, (99121/1000000)⟩⟩, ⟨.polynomial 70, [69, 62, 25, 65, 45], ⟨157, true, (20937/200000)⟩⟩, ⟨.polynomial 71, [20, 61, 39, 63, 30], ⟨137, true, (43337/250000)⟩⟩, ⟨.polynomial 72, [12, 8, 17, 76, 72, 75, 47], ⟨258, true, (3039/12500)⟩⟩, ⟨.polynomial 16, [61, 9, 70, 76, 17, 75, 50], ⟨136, true, (50249/250000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (50249/250000)⟩, ⟨258, true, (3039/12500)⟩, ⟨137, true, (43337/250000)⟩, ⟨157, true, (20937/200000)⟩, ⟨17, true, (99121/1000000)⟩, ⟨358, true, (9137/62500)⟩, ⟨234, true, (3393/25000)⟩, ⟨239, true, (181609/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [15, 24, 62, 78, 41, 76, 52], ⟨469, true, (263097/1000000)⟩⟩, ⟨.polynomial 19, [64, 25, 12, 77, 63, 2, 53], ⟨689, true, (87021/500000)⟩⟩, ⟨.polynomial 23, [87, 4, 40, 42, 86, 25, 49], ⟨47, true, (3933/25000)⟩⟩, ⟨.polynomial 24, [81, 3, 40, 12, 79, 26, 50], ⟨246, true, (69349/500000)⟩⟩, ⟨.polynomial 73, [81, 76, 17, 12, 80, 6, 34], ⟨126, true, (223281/1000000)⟩⟩, ⟨.polynomial 26, [68, 33, 87, 23, 30, 76, 50], ⟨16, true, (205661/1000000)⟩⟩, ⟨.polynomial 29, [16, 21, 82, 29, 45, 75, 59], ⟨356, true, (77719/500000)⟩⟩, ⟨.polynomial 74, [21, 0, 26, 44, 81, 20, 56], ⟨568, true, (161807/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (161807/1000000)⟩, ⟨356, true, (77719/500000)⟩, ⟨16, true, (205661/1000000)⟩, ⟨126, true, (223281/1000000)⟩, ⟨246, true, (69349/500000)⟩, ⟨47, true, (3933/25000)⟩, ⟨689, true, (87021/500000)⟩, ⟨469, true, (263097/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 75, [22, 29, 27, 46, 82, 11, 57], ⟨578, true, (59931/250000)⟩⟩, ⟨.polynomial 76, [44, 70, 81, 23, 31, 72, 55], ⟨467, true, (20379/125000)⟩⟩, ⟨.polynomial 30, [3, 71, 82, 22, 31, 73, 56], ⟨567, true, (75879/500000)⟩⟩, ⟨.polynomial 77, [4, 22, 82, 23, 31, 74, 57], ⟨569, true, (230097/1000000)⟩⟩, ⟨.polynomial 31, [98, 76, 38, 84, 52, 1, 59], ⟨67, true, (158221/1000000)⟩⟩, ⟨.polynomial 78, [23, 77, 90, 85, 22, 2, 60], ⟨267, true, (29973/250000)⟩⟩, ⟨.polynomial 32, [24, 76, 91, 85, 23, 2, 61], ⟨269, true, (170927/1000000)⟩⟩, ⟨.polynomial 33, [81, 13, 76, 14, 29, 73, 49], ⟨478, true, (42409/200000)⟩⟩]
def state15 : List Endpoint := [⟨478, true, (42409/200000)⟩, ⟨269, true, (170927/1000000)⟩, ⟨267, true, (29973/250000)⟩, ⟨67, true, (158221/1000000)⟩, ⟨569, true, (230097/1000000)⟩, ⟨567, true, (75879/500000)⟩, ⟨467, true, (20379/125000)⟩, ⟨578, true, (59931/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [13, 20, 82], ⟨14, true, (349441/1000000)⟩⟩, ⟨.polynomial 79, [101, 21, 20], ⟨15, true, (148403/500000)⟩⟩, ⟨.polynomial 35, [12, 100, 81], ⟨18, true, (391661/1000000)⟩⟩, ⟨.polynomial 80, [6, 100, 77], ⟨69, true, (344221/1000000)⟩⟩, ⟨.polynomial 37, [96, 5, 8], ⟨259, true, (61753/125000)⟩⟩, ⟨.polynomial 38, [56, 21, 36], ⟨134, true, (36007/50000)⟩⟩, ⟨.polynomial 38, [71, 57, 22], ⟨146, false, (46319/100000)⟩⟩, ⟨.polynomial 39, [58, 95, 13], ⟨347, true, (453141/1000000)⟩⟩]
def state16 : List Endpoint := [⟨347, true, (453141/1000000)⟩, ⟨146, false, (46319/100000)⟩, ⟨134, true, (36007/50000)⟩, ⟨259, true, (61753/125000)⟩, ⟨69, true, (344221/1000000)⟩, ⟨18, true, (391661/1000000)⟩, ⟨15, true, (148403/500000)⟩, ⟨14, true, (349441/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨347, true, (453141/1000000)⟩, ⟨146, false, (46319/100000)⟩, ⟨134, true, (36007/50000)⟩, ⟨259, true, (61753/125000)⟩, ⟨69, true, (344221/1000000)⟩, ⟨18, true, (391661/1000000)⟩, ⟨15, true, (148403/500000)⟩, ⟨14, true, (349441/1000000)⟩, ⟨478, true, (42409/200000)⟩, ⟨269, true, (170927/1000000)⟩, ⟨267, true, (29973/250000)⟩, ⟨67, true, (158221/1000000)⟩, ⟨569, true, (230097/1000000)⟩, ⟨567, true, (75879/500000)⟩, ⟨467, true, (20379/125000)⟩, ⟨578, true, (59931/250000)⟩, ⟨568, true, (161807/1000000)⟩, ⟨356, true, (77719/500000)⟩, ⟨126, true, (223281/1000000)⟩, ⟨246, true, (69349/500000)⟩, ⟨47, true, (3933/25000)⟩, ⟨689, true, (87021/500000)⟩, ⟨136, true, (50249/250000)⟩, ⟨137, true, (43337/250000)⟩, ⟨157, true, (20937/200000)⟩, ⟨358, true, (9137/62500)⟩, ⟨234, true, (3393/25000)⟩, ⟨239, true, (181609/1000000)⟩, ⟨123, true, (144859/1000000)⟩, ⟨235, true, (174049/1000000)⟩, ⟨378, true, (32101/100000)⟩, ⟨357, false, (8713/15625)⟩, ⟨127, true, (44727/250000)⟩, ⟨257, false, (510203/1000000)⟩, ⟨69, false, (508897/1000000)⟩, ⟨456, true, (115239/1000000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨259, false, (36429/50000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (2849/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 26, 27, 29, 30, 31, 33, 34, 41, 54, 55, 56, 60, 61, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 81, [39, 17, 22], ⟨156, false, (250133/500000)⟩⟩, ⟨.polynomial 40, [18, 65, 14], ⟨357, true, (100049/250000)⟩⟩, ⟨.polynomial 41, [19, 65, 14], ⟨359, true, (95707/200000)⟩⟩, ⟨.polynomial 43, [61, 17, 59], ⟨146, true, (43629/125000)⟩⟩, ⟨.polynomial 44, [62, 12, 57], ⟨148, true, (79609/200000)⟩⟩, ⟨.polynomial 45, [29, 18, 61], ⟨156, true, (349443/1000000)⟩⟩, ⟨.polynomial 82, [30, 21, 59], ⟨158, true, (437409/1000000)⟩⟩, ⟨.polynomial 46, [4, 44], ⟨589, true, (109301/500000)⟩⟩]
def state17 : List Endpoint := [⟨589, true, (109301/500000)⟩, ⟨158, true, (437409/1000000)⟩, ⟨156, true, (349443/1000000)⟩, ⟨148, true, (79609/200000)⟩, ⟨146, true, (43629/125000)⟩, ⟨359, true, (95707/200000)⟩, ⟨357, true, (100049/250000)⟩, ⟨156, false, (250133/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [62, 9], ⟨149, true, (6107/40000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (148403/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 60, 83, 21, 87, 45, 69], ⟨457, true, (11891/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [45, 61, 84, 22, 83, 32], ⟨789, true, (158633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 33, 16, 86, 91, 83, 39], ⟨236, true, (102753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [59, 34, 17, 87, 90, 73, 72], ⟨456, true, (117623/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 10, 32, 33, 17, 73, 71], ⟨569, true, (254051/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [59, 9, 33, 83, 64, 62, 90], ⟨69, false, (50621/100000)⟩⟩]
def state18 : List Endpoint := [⟨69, false, (50621/100000)⟩, ⟨569, true, (254051/1000000)⟩, ⟨456, true, (117623/1000000)⟩, ⟨236, true, (102753/1000000)⟩, ⟨789, true, (158633/1000000)⟩, ⟨457, true, (11891/100000)⟩, ⟨13, true, (148403/500000)⟩, ⟨149, true, (6107/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [60, 10, 34, 84, 42, 83, 18], ⟨346, true, (102047/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, false⟩, [61, 11, 35, 85, 59, 53], ⟨169, false, (358419/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [51, 31, 28, 86, 89, 43, 48], ⟨368, true, (147061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [60, 15, 41, 2, 48, 89, 63], ⟨256, false, (182517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [61, 16, 42, 3, 61], ⟨346, false, (311267/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [62, 17, 43, 4, 88, 60], ⟨356, false, (138083/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [63, 18, 44, 5, 63], ⟨146, false, (91241/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [64, 81, 46, 23, 88, 84], ⟨157, true, (104823/1000000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (104823/1000000)⟩, ⟨146, false, (91241/200000)⟩, ⟨356, false, (138083/500000)⟩, ⟨346, false, (311267/1000000)⟩, ⟨256, false, (182517/1000000)⟩, ⟨368, true, (147061/1000000)⟩, ⟨169, false, (358419/1000000)⟩, ⟨346, true, (102047/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [63, 18, 46, 41, 102, 14], ⟨36, true, (220957/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [64, 1, 48, 23, 91, 85, 20], ⟨478, true, (235497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 2,1, true⟩, [57, 39, 90, 43, 54, 95, 58], ⟨126, true, (245933/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 0,1, true⟩, [64, 48, 90, 8, 17, 32, 102], ⟨16, true, (103409/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [5, 84, 42, 86, 35, 0], ⟨17, true, (28349/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [6, 85, 43, 87, 99, 73, 9], ⟨257, false, (484969/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [7, 86, 44, 88, 71, 9], ⟨347, false, (573589/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [8, 87, 45, 89, 98, 70, 9], ⟨357, false, (1069/2000)⟩⟩]
def state20 : List Endpoint := [⟨357, false, (1069/2000)⟩, ⟨347, false, (573589/1000000)⟩, ⟨257, false, (484969/1000000)⟩, ⟨17, true, (28349/250000)⟩, ⟨16, true, (103409/500000)⟩, ⟨126, true, (245933/1000000)⟩, ⟨478, true, (235497/1000000)⟩, ⟨36, true, (220957/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 88, 46, 90, 34, 54], ⟨137, true, (93889/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [32, 89, 46, 9, 111, 23, 8], ⟨37, true, (167649/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,6, true⟩, [16, 84, 86, 90, 28, 19], ⟨567, true, (15659/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [17, 85, 87, 91, 28, 51, 27], ⟨578, true, (124027/500000)⟩⟩, ⟨.polynomial 50, [2, 109, 98], ⟨39, true, (260649/500000)⟩⟩, ⟨.polynomial 51, [57, 8, 95], ⟨14, true, (90929/250000)⟩⟩, ⟨.polynomial 52, [114, 9, 14], ⟨15, true, (311219/1000000)⟩⟩, ⟨.polynomial 0, [11, 113, 94], ⟨18, true, (196409/500000)⟩⟩]
def state21 : List Endpoint := [⟨18, true, (196409/500000)⟩, ⟨15, true, (311219/1000000)⟩, ⟨14, true, (90929/250000)⟩, ⟨39, true, (260649/500000)⟩, ⟨578, true, (124027/500000)⟩, ⟨567, true, (15659/100000)⟩, ⟨37, true, (167649/500000)⟩, ⟨137, true, (93889/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨18, true, (196409/500000)⟩, ⟨15, true, (311219/1000000)⟩, ⟨14, true, (90929/250000)⟩, ⟨39, true, (260649/500000)⟩, ⟨578, true, (124027/500000)⟩, ⟨567, true, (15659/100000)⟩, ⟨37, true, (167649/500000)⟩, ⟨137, true, (93889/500000)⟩, ⟨357, false, (1069/2000)⟩, ⟨347, false, (573589/1000000)⟩, ⟨257, false, (484969/1000000)⟩, ⟨16, true, (103409/500000)⟩, ⟨126, true, (245933/1000000)⟩, ⟨478, true, (235497/1000000)⟩, ⟨157, true, (104823/1000000)⟩, ⟨146, false, (91241/200000)⟩, ⟨368, true, (147061/1000000)⟩, ⟨346, true, (102047/500000)⟩, ⟨69, false, (50621/100000)⟩, ⟨569, true, (254051/1000000)⟩, ⟨456, true, (117623/1000000)⟩, ⟨236, true, (102753/1000000)⟩, ⟨789, true, (158633/1000000)⟩, ⟨457, true, (11891/100000)⟩, ⟨13, true, (148403/500000)⟩, ⟨149, true, (6107/40000)⟩, ⟨146, true, (43629/125000)⟩, ⟨269, true, (170927/1000000)⟩, ⟨267, true, (29973/250000)⟩, ⟨467, true, (20379/125000)⟩, ⟨356, true, (77719/500000)⟩, ⟨246, true, (69349/500000)⟩, ⟨689, true, (87021/500000)⟩, ⟨136, true, (50249/250000)⟩, ⟨358, true, (9137/62500)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨259, false, (36429/50000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (2849/4000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (347/500)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 49, 50, 54, 57, 59, 61, 62, 65, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 83, [31, 12, 26], ⟨124, true, (733663/1000000)⟩⟩, ⟨.polynomial 84, [68, 29, 6], ⟨257, true, (184741/500000)⟩⟩, ⟨.polynomial 53, [69, 29, 21], ⟨259, true, (258989/500000)⟩⟩, ⟨.polynomial 54, [20, 36, 29], ⟨134, true, (377061/500000)⟩⟩, ⟨.polynomial 55, [21, 67, 33], ⟨347, true, (230063/500000)⟩⟩, ⟨.polynomial 56, [35, 68, 10], ⟨357, true, (101257/250000)⟩⟩, ⟨.polynomial 58, [39, 22, 60], ⟨138, true, (441057/1000000)⟩⟩, ⟨.polynomial 59, [14, 68, 58], ⟨139, true, (186889/500000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (186889/500000)⟩, ⟨138, true, (441057/1000000)⟩, ⟨357, true, (101257/250000)⟩, ⟨347, true, (230063/500000)⟩, ⟨134, true, (377061/500000)⟩, ⟨259, true, (258989/500000)⟩, ⟨257, true, (184741/500000)⟩, ⟨124, true, (733663/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [71, 24, 58], ⟨378, true, (333061/1000000)⟩⟩, ⟨.polynomial 61, [25, 71, 41], ⟨389, true, (414103/1000000)⟩⟩, ⟨.polynomial 63, [67, 23, 62], ⟨148, true, (421497/1000000)⟩⟩, ⟨.polynomial 64, [25, 16, 66], ⟨156, true, (354413/1000000)⟩⟩, ⟨.polynomial 65, [26, 16, 64], ⟨158, true, (445877/1000000)⟩⟩, ⟨.polynomial 66, [65, 64, 35], ⟨189, true, (344633/1000000)⟩⟩, ⟨.polynomial 3, [92, 48, 91, 84, 61], ⟨235, true, (44703/250000)⟩⟩, ⟨.polynomial 67, [93, 8, 39, 85, 62], ⟨123, true, (4803/31250)⟩⟩]
def state23 : List Endpoint := [⟨123, true, (4803/31250)⟩, ⟨235, true, (44703/250000)⟩, ⟨189, true, (344633/1000000)⟩, ⟨158, true, (445877/1000000)⟩, ⟨156, true, (354413/1000000)⟩, ⟨148, true, (421497/1000000)⟩, ⟨389, true, (414103/1000000)⟩, ⟨378, true, (333061/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 68, [94, 7, 22, 86, 63], ⟨237, true, (69609/500000)⟩⟩, ⟨.polynomial 4, [95, 7, 20, 87, 64], ⟨239, true, (194843/1000000)⟩⟩, ⟨.polynomial 5, [2, 83, 88, 14, 55], ⟨234, true, (146117/1000000)⟩⟩, ⟨.polynomial 85, [21, 74, 30, 76, 34], ⟨17, true, (58153/500000)⟩⟩, ⟨.polynomial 86, [19, 75, 32, 77, 35], ⟨127, true, (12481/62500)⟩⟩, ⟨.polynomial 70, [85, 78, 28, 81, 61], ⟨157, true, (53573/500000)⟩⟩, ⟨.polynomial 71, [18, 77, 55, 79, 37], ⟨137, true, (97353/500000)⟩⟩, ⟨.polynomial 15, [19, 90, 49, 8, 56, 92, 66], ⟨346, true, (20707/100000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (20707/100000)⟩, ⟨137, true, (97353/500000)⟩, ⟨157, true, (53573/500000)⟩, ⟨127, true, (12481/62500)⟩, ⟨17, true, (58153/500000)⟩, ⟨234, true, (146117/1000000)⟩, ⟨239, true, (194843/1000000)⟩, ⟨237, true, (69609/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 72, [13, 9, 17, 93, 89, 92, 64], ⟨258, true, (64293/250000)⟩⟩, ⟨.polynomial 16, [78, 10, 87, 93, 17, 92, 67], ⟨136, true, (20477/100000)⟩⟩, ⟨.polynomial 17, [89, 1, 76, 11, 17, 93, 36], ⟨368, true, (5899/40000)⟩⟩, ⟨.polynomial 18, [53, 24, 80, 96, 52, 94, 70], ⟨469, true, (300859/1000000)⟩⟩, ⟨.polynomial 87, [85, 3, 80, 97, 17, 26, 71], ⟨478, true, (240169/1000000)⟩⟩, ⟨.polynomial 19, [83, 26, 15, 96, 82, 4, 72], ⟨689, true, (185411/1000000)⟩⟩, ⟨.polynomial 23, [106, 7, 53, 54, 105, 26, 68], ⟨47, true, (85683/500000)⟩⟩, ⟨.polynomial 24, [100, 5, 51, 15, 98, 27, 69], ⟨246, true, (147183/1000000)⟩⟩]
def state25 : List Endpoint := [⟨246, true, (147183/1000000)⟩, ⟨47, true, (85683/500000)⟩, ⟨689, true, (185411/1000000)⟩, ⟨478, true, (240169/1000000)⟩, ⟨469, true, (300859/1000000)⟩, ⟨368, true, (5899/40000)⟩, ⟨136, true, (20477/100000)⟩, ⟨258, true, (64293/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨246, true, (147183/1000000)⟩, ⟨47, true, (85683/500000)⟩, ⟨689, true, (185411/1000000)⟩, ⟨478, true, (240169/1000000)⟩, ⟨469, true, (300859/1000000)⟩, ⟨368, true, (5899/40000)⟩, ⟨136, true, (20477/100000)⟩, ⟨346, true, (20707/100000)⟩, ⟨137, true, (97353/500000)⟩, ⟨157, true, (53573/500000)⟩, ⟨127, true, (12481/62500)⟩, ⟨17, true, (58153/500000)⟩, ⟨234, true, (146117/1000000)⟩, ⟨239, true, (194843/1000000)⟩, ⟨237, true, (69609/500000)⟩, ⟨123, true, (4803/31250)⟩, ⟨235, true, (44703/250000)⟩, ⟨158, true, (445877/1000000)⟩, ⟨156, true, (354413/1000000)⟩, ⟨148, true, (421497/1000000)⟩, ⟨139, true, (186889/500000)⟩, ⟨357, true, (101257/250000)⟩, ⟨347, true, (230063/500000)⟩, ⟨134, true, (377061/500000)⟩, ⟨124, true, (733663/1000000)⟩, ⟨18, true, (196409/500000)⟩, ⟨15, true, (311219/1000000)⟩, ⟨39, true, (260649/500000)⟩, ⟨357, false, (1069/2000)⟩, ⟨347, false, (573589/1000000)⟩, ⟨257, false, (484969/1000000)⟩, ⟨69, false, (50621/100000)⟩, ⟨569, true, (254051/1000000)⟩, ⟨456, true, (117623/1000000)⟩, ⟨236, true, (102753/1000000)⟩, ⟨13, true, (148403/500000)⟩, ⟨146, true, (43629/125000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨389, false, (27783879007/50000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨59, false, (31081696377/50000000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨29, false, (541084518369/1000000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 26, 27, 28, 31, 32, 33, 35, 40, 41, 42, 50, 51, 52, 53, 56, 58, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 88, [24, 64, 36, 14, 0, 8, 29], ⟨126, true, (25363/100000)⟩⟩, ⟨.polynomial 26, [56, 28, 73, 21, 26, 64, 39], ⟨16, true, (107773/500000)⟩⟩, ⟨.polynomial 29, [18, 38, 69, 25, 36, 63, 47], ⟨356, true, (84453/500000)⟩⟩, ⟨.polynomial 76, [10, 56, 67, 22, 25, 58, 42], ⟨467, true, (175229/1000000)⟩⟩, ⟨.polynomial 30, [1, 57, 68, 21, 25, 59, 43], ⟨567, true, (164143/1000000)⟩⟩, ⟨.polynomial 31, [81, 61, 31, 69, 40, 0, 45], ⟨67, true, (167971/1000000)⟩⟩, ⟨.polynomial 89, [18, 62, 30, 70, 21, 2, 48], ⟨267, true, (25253/200000)⟩⟩, ⟨.polynomial 90, [19, 61, 31, 70, 22, 11, 49], ⟨269, true, (90119/500000)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (90119/500000)⟩, ⟨267, true, (25253/200000)⟩, ⟨67, true, (167971/1000000)⟩, ⟨567, true, (164143/1000000)⟩, ⟨467, true, (175229/1000000)⟩, ⟨356, true, (84453/500000)⟩, ⟨16, true, (107773/500000)⟩, ⟨126, true, (25363/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 34, [9, 19, 66], ⟨14, true, (5948/15625)⟩⟩, ⟨.polynomial 79, [83, 20, 18], ⟨15, true, (79113/250000)⟩⟩, ⟨.polynomial 35, [8, 82, 65], ⟨18, true, (200773/500000)⟩⟩, ⟨.polynomial 80, [5, 82, 61], ⟨69, true, (353971/1000000)⟩⟩, ⟨.polynomial 91, [12, 11, 48], ⟨124, true, (149969/200000)⟩⟩, ⟨.polynomial 92, [13, 6, 9], ⟨247, true, (448677/1000000)⟩⟩, ⟨.polynomial 93, [58, 81, 13], ⟨156, false, (473027/1000000)⟩⟩, ⟨.polynomial 37, [82, 7, 47], ⟨259, true, (527289/1000000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (527289/1000000)⟩, ⟨156, false, (473027/1000000)⟩, ⟨247, true, (448677/1000000)⟩, ⟨124, true, (149969/200000)⟩, ⟨69, true, (353971/1000000)⟩, ⟨18, true, (200773/500000)⟩, ⟨15, true, (79113/250000)⟩, ⟨14, true, (5948/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [23, 22, 52], ⟨134, true, (95109/125000)⟩⟩, ⟨.polynomial 39, [24, 81, 13], ⟨347, true, (475299/1000000)⟩⟩, ⟨.polynomial 81, [15, 24, 36], ⟨135, true, (728089/1000000)⟩⟩, ⟨.polynomial 40, [16, 83, 14], ⟨357, true, (426049/1000000)⟩⟩, ⟨.polynomial 94, [84, 25, 71], ⟨378, true, (13339/40000)⟩⟩, ⟨.polynomial 43, [79, 17, 77], ⟨146, true, (361229/1000000)⟩⟩, ⟨.polynomial 44, [80, 25, 75], ⟨148, true, (426169/1000000)⟩⟩, ⟨.polynomial 45, [32, 18, 79], ⟨156, true, (364289/1000000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (364289/1000000)⟩, ⟨148, true, (426169/1000000)⟩, ⟨146, true, (361229/1000000)⟩, ⟨378, true, (13339/40000)⟩, ⟨357, true, (426049/1000000)⟩, ⟨135, true, (728089/1000000)⟩, ⟨347, true, (475299/1000000)⟩, ⟨134, true, (95109/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 95, [3, 52], ⟨358, true, (3981/25000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (79113/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [57, 76, 97, 20, 101, 59, 85], ⟨457, true, (23897/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [73, 29, 15, 99, 104, 96, 40], ⟨236, true, (104209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [74, 30, 16, 100, 103, 88, 87], ⟨456, true, (1863/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [74, 7, 28, 29, 13, 88, 86], ⟨569, true, (54701/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [75, 88, 40, 16, 14, 89, 87], ⟨579, true, (8717/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 0,9, false⟩, [75, 7, 30, 98, 80, 78, 104], ⟨69, false, (504751/1000000)⟩⟩]
def state29 : List Endpoint := [⟨69, false, (504751/1000000)⟩, ⟨579, true, (8717/62500)⟩, ⟨569, true, (54701/200000)⟩, ⟨456, true, (1863/15625)⟩, ⟨236, true, (104209/1000000)⟩, ⟨457, true, (23897/200000)⟩, ⟨13, true, (79113/250000)⟩, ⟨358, true, (3981/25000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨69, false, (504751/1000000)⟩, ⟨579, true, (8717/62500)⟩, ⟨569, true, (54701/200000)⟩, ⟨456, true, (1863/15625)⟩, ⟨236, true, (104209/1000000)⟩, ⟨457, true, (23897/200000)⟩, ⟨13, true, (79113/250000)⟩, ⟨358, true, (3981/25000)⟩, ⟨156, true, (364289/1000000)⟩, ⟨148, true, (426169/1000000)⟩, ⟨146, true, (361229/1000000)⟩, ⟨378, true, (13339/40000)⟩, ⟨357, true, (426049/1000000)⟩, ⟨135, true, (728089/1000000)⟩, ⟨347, true, (475299/1000000)⟩, ⟨134, true, (95109/125000)⟩, ⟨156, false, (473027/1000000)⟩, ⟨124, true, (149969/200000)⟩, ⟨18, true, (200773/500000)⟩, ⟨14, true, (5948/15625)⟩, ⟨269, true, (90119/500000)⟩, ⟨267, true, (25253/200000)⟩, ⟨567, true, (164143/1000000)⟩, ⟨467, true, (175229/1000000)⟩, ⟨356, true, (84453/500000)⟩, ⟨126, true, (25363/100000)⟩, ⟨246, true, (147183/1000000)⟩, ⟨47, true, (85683/500000)⟩, ⟨689, true, (185411/1000000)⟩, ⟨136, true, (20477/100000)⟩, ⟨137, true, (97353/500000)⟩, ⟨127, true, (12481/62500)⟩, ⟨234, true, (146117/1000000)⟩, ⟨123, true, (4803/31250)⟩, ⟨235, true, (44703/250000)⟩, ⟨347, false, (573589/1000000)⟩, ⟨257, false, (484969/1000000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨348, false, (742725337/4000000000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 38, 40, 42, 44, 47, 48, 61, 62, 69, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [43, 8, 25, 63, 32, 62, 15], ⟨346, true, (214623/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, false⟩, [44, 9, 26, 64, 43, 38], ⟨169, false, (70311/200000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [38, 24, 23, 65, 67, 9, 13], ⟨368, true, (3909/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [44, 13, 32, 2, 35, 47], ⟨246, false, (236691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [45, 14, 33, 3, 38, 68, 47], ⟨256, false, (81023/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [46, 15, 34, 4, 46], ⟨346, false, (4614/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [47, 16, 35, 5, 68, 45], ⟨356, false, (64913/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [48, 17, 36, 6, 48], ⟨136, false, (285443/1000000)⟩⟩]
def state30 : List Endpoint := [⟨136, false, (285443/1000000)⟩, ⟨356, false, (64913/250000)⟩, ⟨346, false, (4614/15625)⟩, ⟨256, false, (81023/500000)⟩, ⟨246, false, (236691/1000000)⟩, ⟨368, true, (3909/25000)⟩, ⟨169, false, (70311/200000)⟩, ⟨346, true, (214623/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [49, 18, 37, 7, 49], ⟨146, false, (220951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [50, 63, 39, 23, 15, 28], ⟨17, true, (3757/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [51, 64, 40, 24, 50, 48], ⟨378, false, (426771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 65, 41, 25, 24, 68], ⟨157, true, (27493/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [47, 35, 72, 11, 45, 29, 43], ⟨126, true, (53513/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [52, 21, 42, 37, 84, 19], ⟨36, true, (116317/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 2, 44, 26, 75, 70, 23], ⟨478, true, (258689/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [4, 63, 12, 75, 21, 5, 33], ⟨16, true, (224289/1000000)⟩⟩]
def state31 : List Endpoint := [⟨16, true, (224289/1000000)⟩, ⟨478, true, (258689/1000000)⟩, ⟨36, true, (116317/500000)⟩, ⟨126, true, (53513/200000)⟩, ⟨157, true, (27493/250000)⟩, ⟨378, false, (426771/1000000)⟩, ⟨17, true, (3757/31250)⟩, ⟨146, false, (220951/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [7, 69, 39, 70, 35, 0], ⟨17, true, (31829/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [8, 70, 40, 71, 61, 13], ⟨247, false, (553103/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [9, 71, 41, 72, 82, 61, 13], ⟨257, false, (117457/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [10, 72, 42, 73, 60, 13], ⟨347, false, (140229/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [11, 73, 43, 74, 82, 59, 13], ⟨357, false, (130149/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 74, 44, 75, 36, 50], ⟨137, true, (203223/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, true⟩, [13, 75, 45, 76, 21, 14], ⟨367, false, (12013/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,6, false⟩, [14, 76, 46, 77, 26, 39], ⟨567, false, (124417/500000)⟩⟩]
def state32 : List Endpoint := [⟨567, false, (124417/500000)⟩, ⟨367, false, (12013/100000)⟩, ⟨137, true, (203223/1000000)⟩, ⟨357, false, (130149/250000)⟩, ⟨347, false, (140229/250000)⟩, ⟨257, false, (117457/250000)⟩, ⟨247, false, (553103/1000000)⟩, ⟨17, true, (31829/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [40, 77, 46, 12, 95, 30, 10], ⟨37, true, (178007/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,6, true⟩, [23, 72, 74, 78, 33, 27], ⟨567, true, (168721/1000000)⟩⟩, ⟨.polynomial 50, [1, 93, 84], ⟨39, true, (271007/500000)⟩⟩, ⟨.polynomial 51, [54, 10, 81], ⟨14, true, (195841/500000)⟩⟩, ⟨.polynomial 52, [97, 11, 16], ⟨15, true, (20643/62500)⟩⟩, ⟨.polynomial 83, [55, 16, 39], ⟨124, true, (775977/1000000)⟩⟩, ⟨.polynomial 96, [93, 17, 38], ⟨125, true, (362427/500000)⟩⟩, ⟨.polynomial 53, [94, 51, 33], ⟨259, true, (546743/1000000)⟩⟩]
def state33 : List Endpoint := [⟨259, true, (546743/1000000)⟩, ⟨125, true, (362427/500000)⟩, ⟨124, true, (775977/1000000)⟩, ⟨15, true, (20643/62500)⟩, ⟨14, true, (195841/500000)⟩, ⟨39, true, (271007/500000)⟩, ⟨567, true, (168721/1000000)⟩, ⟨37, true, (178007/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨259, true, (546743/1000000)⟩, ⟨125, true, (362427/500000)⟩, ⟨124, true, (775977/1000000)⟩, ⟨15, true, (20643/62500)⟩, ⟨14, true, (195841/500000)⟩, ⟨39, true, (271007/500000)⟩, ⟨567, true, (168721/1000000)⟩, ⟨37, true, (178007/500000)⟩, ⟨567, false, (124417/500000)⟩, ⟨367, false, (12013/100000)⟩, ⟨137, true, (203223/1000000)⟩, ⟨357, false, (130149/250000)⟩, ⟨347, false, (140229/250000)⟩, ⟨257, false, (117457/250000)⟩, ⟨247, false, (553103/1000000)⟩, ⟨478, true, (258689/1000000)⟩, ⟨126, true, (53513/200000)⟩, ⟨157, true, (27493/250000)⟩, ⟨146, false, (220951/500000)⟩, ⟨136, false, (285443/1000000)⟩, ⟨368, true, (3909/25000)⟩, ⟨346, true, (214623/1000000)⟩, ⟨69, false, (504751/1000000)⟩, ⟨579, true, (8717/62500)⟩, ⟨456, true, (1863/15625)⟩, ⟨236, true, (104209/1000000)⟩, ⟨457, true, (23897/200000)⟩, ⟨13, true, (79113/250000)⟩, ⟨358, true, (3981/25000)⟩, ⟨146, true, (361229/1000000)⟩, ⟨467, true, (175229/1000000)⟩, ⟨356, true, (84453/500000)⟩, ⟨689, true, (185411/1000000)⟩, ⟨136, true, (20477/100000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨138, false, (231121449/400000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 23, 24, 29, 31, 32, 33, 35, 36, 37, 38, 39, 42, 55, 56, 60, 61, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [21, 33, 29], ⟨134, true, (390311/500000)⟩⟩, ⟨.polynomial 55, [22, 55, 31], ⟨347, true, (120713/250000)⟩⟩, ⟨.polynomial 55, [14, 23, 56], ⟨467, false, (253293/1000000)⟩⟩, ⟨.polynomial 56, [34, 57, 9], ⟨357, true, (430627/1000000)⟩⟩, ⟨.polynomial 58, [37, 24, 51], ⟨138, true, (45413/100000)⟩⟩, ⟨.polynomial 60, [59, 25, 49], ⟨378, true, (8559/25000)⟩⟩, ⟨.polynomial 61, [26, 59, 38], ⟨389, true, (434771/1000000)⟩⟩, ⟨.polynomial 63, [56, 22, 52], ⟨148, true, (444689/1000000)⟩⟩]
def state34 : List Endpoint := [⟨148, true, (444689/1000000)⟩, ⟨389, true, (434771/1000000)⟩, ⟨378, true, (8559/25000)⟩, ⟨138, true, (45413/100000)⟩, ⟨357, true, (430627/1000000)⟩, ⟨467, false, (253293/1000000)⟩, ⟨347, true, (120713/250000)⟩, ⟨134, true, (390311/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [25, 14, 56], ⟨156, true, (371693/1000000)⟩⟩, ⟨.polynomial 2, [67, 25, 11, 66, 48], ⟨246, true, (148431/1000000)⟩⟩, ⟨.polynomial 3, [76, 38, 75, 69, 52], ⟨235, true, (18153/100000)⟩⟩, ⟨.polynomial 67, [77, 6, 38, 70, 53], ⟨123, true, (160511/1000000)⟩⟩, ⟨.polynomial 68, [78, 6, 19, 71, 54], ⟨237, true, (14547/100000)⟩⟩, ⟨.polynomial 4, [79, 6, 18, 72, 55], ⟨239, true, (203463/1000000)⟩⟩, ⟨.polynomial 5, [2, 69, 73, 13, 49], ⟨234, true, (151479/1000000)⟩⟩, ⟨.polynomial 97, [14, 69, 36, 25, 27], ⟨136, true, (103593/500000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (103593/500000)⟩, ⟨234, true, (151479/1000000)⟩, ⟨239, true, (203463/1000000)⟩, ⟨237, true, (14547/100000)⟩, ⟨123, true, (160511/1000000)⟩, ⟨235, true, (18153/100000)⟩, ⟨246, true, (148431/1000000)⟩, ⟨156, true, (371693/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 98, [43, 45, 20, 0, 53], ⟨16, true, (11347/50000)⟩⟩, ⟨.polynomial 85, [21, 65, 0, 66, 35], ⟨17, true, (130191/1000000)⟩⟩, ⟨.polynomial 86, [20, 66, 34, 67, 36], ⟨127, true, (219617/1000000)⟩⟩, ⟨.polynomial 71, [18, 67, 3, 68, 37], ⟨137, true, (12993/62500)⟩⟩, ⟨.polynomial 99, [41, 68, 74, 49, 39], ⟨467, true, (187617/1000000)⟩⟩, ⟨.polynomial 100, [42, 67, 74, 50, 40], ⟨469, true, (32747/100000)⟩⟩, ⟨.polynomial 101, [53, 70, 76, 13, 41], ⟨567, true, (44033/250000)⟩⟩, ⟨.polynomial 11, [54, 69, 76, 14, 42], ⟨569, true, (143097/500000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (143097/500000)⟩, ⟨567, true, (44033/250000)⟩, ⟨469, true, (32747/100000)⟩, ⟨467, true, (187617/1000000)⟩, ⟨137, true, (12993/62500)⟩, ⟨127, true, (219617/1000000)⟩, ⟨17, true, (130191/1000000)⟩, ⟨16, true, (11347/50000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 102, [44, 67, 77, 68, 33], ⟨689, true, (48261/250000)⟩⟩, ⟨.polynomial 103, [21, 74, 5, 51, 37], ⟨157, true, (115681/1000000)⟩⟩, ⟨.polynomial 104, [24, 74, 80, 75, 23], ⟨137, true, (211431/1000000)⟩⟩, ⟨.polynomial 105, [1, 70, 50, 75, 35], ⟨179, true, (95361/1000000)⟩⟩, ⟨.polynomial 13, [89, 3, 88, 71, 50], ⟨789, true, (163437/1000000)⟩⟩, ⟨.polynomial 106, [77, 14, 83, 31, 2, 19, 43], ⟨136, true, (53171/250000)⟩⟩, ⟨.polynomial 15, [29, 87, 59, 19, 0, 88, 69], ⟨346, true, (216573/1000000)⟩⟩, ⟨.polynomial 72, [23, 20, 26, 89, 86, 32, 68], ⟨258, true, (26953/100000)⟩⟩]
def state37 : List Endpoint := [⟨258, true, (26953/100000)⟩, ⟨346, true, (216573/1000000)⟩, ⟨136, true, (53171/250000)⟩, ⟨789, true, (163437/1000000)⟩, ⟨179, true, (95361/1000000)⟩, ⟨137, true, (211431/1000000)⟩, ⟨157, true, (115681/1000000)⟩, ⟨689, true, (48261/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨258, true, (26953/100000)⟩, ⟨346, true, (216573/1000000)⟩, ⟨789, true, (163437/1000000)⟩, ⟨179, true, (95361/1000000)⟩, ⟨137, true, (211431/1000000)⟩, ⟨157, true, (115681/1000000)⟩, ⟨569, true, (143097/500000)⟩, ⟨567, true, (44033/250000)⟩, ⟨469, true, (32747/100000)⟩, ⟨467, true, (187617/1000000)⟩, ⟨127, true, (219617/1000000)⟩, ⟨17, true, (130191/1000000)⟩, ⟨234, true, (151479/1000000)⟩, ⟨239, true, (203463/1000000)⟩, ⟨237, true, (14547/100000)⟩, ⟨123, true, (160511/1000000)⟩, ⟨235, true, (18153/100000)⟩, ⟨156, true, (371693/1000000)⟩, ⟨378, true, (8559/25000)⟩, ⟨134, true, (390311/500000)⟩, ⟨259, true, (546743/1000000)⟩, ⟨125, true, (362427/500000)⟩, ⟨124, true, (775977/1000000)⟩, ⟨15, true, (20643/62500)⟩, ⟨357, false, (130149/250000)⟩, ⟨347, false, (140229/250000)⟩, ⟨257, false, (117457/250000)⟩, ⟨69, false, (504751/1000000)⟩, ⟨456, true, (1863/15625)⟩, ⟨236, true, (104209/1000000)⟩, ⟨13, true, (79113/250000)⟩, ⟨146, true, (361229/1000000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨89, false, (10561663961/12500000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (1062708501/5000000000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 23, 26, 31, 32, 33, 34, 35, 43, 44, 45, 54, 56, 57, 59, 61, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 107, [44, 16, 50, 21, 4, 52, 26], ⟨136, true, (44253/200000)⟩⟩, ⟨.polynomial 17, [51, 1, 42, 17, 19, 53, 27], ⟨368, true, (157053/1000000)⟩⟩, ⟨.polynomial 108, [43, 22, 4, 54, 42, 2, 28], ⟨689, true, (24241/125000)⟩⟩, ⟨.polynomial 24, [56, 2, 31, 18, 55, 22, 36], ⟨246, true, (77429/500000)⟩⟩, ⟨.polynomial 88, [26, 54, 35, 18, 0, 8, 29], ⟨126, true, (280711/1000000)⟩⟩, ⟨.polynomial 29, [21, 36, 57, 24, 34, 53, 42], ⟨356, true, (175613/1000000)⟩⟩, ⟨.polynomial 31, [65, 50, 29, 56, 36, 13, 39], ⟨67, true, (89117/500000)⟩⟩, ⟨.polynomial 89, [19, 51, 29, 57, 22, 16, 41], ⟨267, true, (33777/250000)⟩⟩]
def state38 : List Endpoint := [⟨267, true, (33777/250000)⟩, ⟨67, true, (89117/500000)⟩, ⟨356, true, (175613/1000000)⟩, ⟨126, true, (280711/1000000)⟩, ⟨246, true, (77429/500000)⟩, ⟨689, true, (24241/125000)⟩, ⟨368, true, (157053/1000000)⟩, ⟨136, true, (44253/200000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 109, [67, 50, 31, 57, 38, 14, 41], ⟨69, true, (373527/1000000)⟩⟩, ⟨.polynomial 90, [21, 51, 31, 58, 24, 17, 43], ⟨269, true, (193883/1000000)⟩⟩, ⟨.polynomial 79, [67, 21, 15], ⟨15, true, (42359/125000)⟩⟩, ⟨.polynomial 91, [7, 6, 42], ⟨124, true, (398399/500000)⟩⟩, ⟨.polynomial 93, [48, 64, 7], ⟨156, false, (222973/500000)⟩⟩, ⟨.polynomial 37, [65, 3, 19], ⟨259, true, (573077/1000000)⟩⟩, ⟨.polynomial 38, [15, 13, 45], ⟨134, true, (799067/1000000)⟩⟩, ⟨.polynomial 38, [49, 16, 14], ⟨146, false, (423457/1000000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (423457/1000000)⟩, ⟨134, true, (799067/1000000)⟩, ⟨259, true, (573077/1000000)⟩, ⟨156, false, (222973/500000)⟩, ⟨124, true, (398399/500000)⟩, ⟨15, true, (42359/125000)⟩, ⟨269, true, (193883/1000000)⟩, ⟨69, true, (373527/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 110, [50, 20, 61], ⟨347, false, (8701/15625)⟩⟩, ⟨.polynomial 39, [18, 67, 26], ⟨347, true, (49719/100000)⟩⟩, ⟨.polynomial 81, [12, 17, 35], ⟨135, true, (768571/1000000)⟩⟩, ⟨.polynomial 94, [69, 17, 60], ⟨378, true, (343053/1000000)⟩⟩, ⟨.polynomial 43, [65, 29, 64], ⟨146, true, (373617/1000000)⟩⟩, ⟨.polynomial 111, [5, 29, 63], ⟨149, true, (183013/1000000)⟩⟩, ⟨.polynomial 45, [27, 29, 66], ⟨156, true, (384813/1000000)⟩⟩, ⟨.polynomial 112, [10, 29, 65], ⟨159, true, (7453/62500)⟩⟩]
def state40 : List Endpoint := [⟨159, true, (7453/62500)⟩, ⟨156, true, (384813/1000000)⟩, ⟨149, true, (183013/1000000)⟩, ⟨146, true, (373617/1000000)⟩, ⟨378, true, (343053/1000000)⟩, ⟨135, true, (768571/1000000)⟩, ⟨347, true, (49719/100000)⟩, ⟨347, false, (8701/15625)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 113, [68, 27, 64], ⟨169, true, (281361/1000000)⟩⟩, ⟨.polynomial 95, [5, 49], ⟨358, true, (42119/250000)⟩⟩, ⟨.polynomial 49, [15], ⟨13, true, (42359/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [54, 67, 82, 20, 85, 55, 73], ⟨457, true, (59929/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 25, 19, 84, 88, 82, 41], ⟨236, true, (52579/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [67, 26, 20, 85, 87, 76, 75], ⟨456, true, (120437/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [67, 9, 25, 26, 67], ⟨126, false, (340627/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 10, 26, 27, 17, 77, 7], ⟨569, true, (38007/125000)⟩⟩]
def state41 : List Endpoint := [⟨569, true, (38007/125000)⟩, ⟨126, false, (340627/1000000)⟩, ⟨456, true, (120437/1000000)⟩, ⟨236, true, (52579/500000)⟩, ⟨457, true, (59929/500000)⟩, ⟨13, true, (42359/125000)⟩, ⟨358, true, (42119/250000)⟩, ⟨169, true, (281361/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨569, true, (38007/125000)⟩, ⟨126, false, (340627/1000000)⟩, ⟨456, true, (120437/1000000)⟩, ⟨236, true, (52579/500000)⟩, ⟨457, true, (59929/500000)⟩, ⟨13, true, (42359/125000)⟩, ⟨358, true, (42119/250000)⟩, ⟨169, true, (281361/1000000)⟩, ⟨156, true, (384813/1000000)⟩, ⟨149, true, (183013/1000000)⟩, ⟨146, true, (373617/1000000)⟩, ⟨378, true, (343053/1000000)⟩, ⟨135, true, (768571/1000000)⟩, ⟨347, true, (49719/100000)⟩, ⟨347, false, (8701/15625)⟩, ⟨134, true, (799067/1000000)⟩, ⟨156, false, (222973/500000)⟩, ⟨124, true, (398399/500000)⟩, ⟨267, true, (33777/250000)⟩, ⟨356, true, (175613/1000000)⟩, ⟨126, true, (280711/1000000)⟩, ⟨246, true, (77429/500000)⟩, ⟨136, true, (44253/200000)⟩, ⟨137, true, (211431/1000000)⟩, ⟨567, true, (44033/250000)⟩, ⟨469, true, (32747/100000)⟩, ⟨467, true, (187617/1000000)⟩, ⟨127, true, (219617/1000000)⟩, ⟨234, true, (151479/1000000)⟩, ⟨123, true, (160511/1000000)⟩, ⟨235, true, (18153/100000)⟩, ⟨257, false, (117457/250000)⟩, ⟨159, false, (6896701851/25000000000)⟩, ⟨135, false, (8567/10000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨129, false, (230627416947/500000000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨124, false, (27159412871/31250000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (17338151/125000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨345, true, (1433/10000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 24, 26, 27, 28, 31, 36, 39, 40, 41, 42, 44, 47, 48, 58, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 91, 92] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [36, 8, 20, 48, 28, 47, 15], ⟨346, true, (27693/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 1,9, false⟩, [37, 9, 21, 49, 36, 33], ⟨169, false, (34543/100000)⟩⟩, ⟨.barycentric ⟨(2,5,7), 6, 3,8, false⟩, [33, 26, 20, 50, 52, 8, 13], ⟨368, true, (164201/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,4, true⟩, [37, 13, 25, 2, 31, 40], ⟨246, false, (203119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, true⟩, [38, 14, 26, 3, 34, 53, 40], ⟨256, false, (25453/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [39, 15, 27, 4, 39], ⟨346, false, (266413/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [40, 16, 28, 5, 40], ⟨136, false, (133067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [41, 17, 29, 6, 41], ⟨146, false, (209243/500000)⟩⟩]
def state42 : List Endpoint := [⟨146, false, (209243/500000)⟩, ⟨136, false, (133067/500000)⟩, ⟨346, false, (266413/1000000)⟩, ⟨256, false, (25453/200000)⟩, ⟨246, false, (203119/1000000)⟩, ⟨368, true, (164201/1000000)⟩, ⟨169, false, (34543/100000)⟩, ⟨346, true, (27693/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [42, 51, 31, 21, 20, 52], ⟨157, true, (117037/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [23, 35, 55, 8, 38, 26, 36], ⟨126, true, (29029/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [43, 18, 32, 29, 61, 15], ⟨36, true, (253421/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [3, 53, 37, 54, 48, 7], ⟨247, false, (527961/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [4, 54, 38, 55, 61, 48, 7], ⟨257, false, (17701/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [5, 55, 39, 56, 34, 14], ⟨267, false, (154819/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [6, 56, 40, 57, 48, 8], ⟨347, false, (53769/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [7, 57, 41, 58, 30, 37], ⟨137, true, (56687/250000)⟩⟩]
def state43 : List Endpoint := [⟨137, true, (56687/250000)⟩, ⟨347, false, (53769/100000)⟩, ⟨267, false, (154819/1000000)⟩, ⟨257, false, (17701/40000)⟩, ⟨247, false, (527961/1000000)⟩, ⟨36, true, (253421/1000000)⟩, ⟨126, true, (29029/100000)⟩, ⟨157, true, (117037/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,6, true⟩, [8, 58, 42, 59, 15, 9], ⟨367, false, (19723/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [9, 59, 43, 60, 26, 24], ⟨179, true, (103197/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [34, 60, 42, 9, 69, 23, 7], ⟨37, true, (382857/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [17, 58, 1, 61, 29, 44], ⟨467, true, (188753/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,6, true⟩, [18, 59, 2, 62, 28, 20], ⟨567, true, (185463/1000000)⟩⟩, ⟨.polynomial 83, [42, 11, 31], ⟨124, true, (163753/200000)⟩⟩, ⟨.polynomial 96, [58, 70, 12], ⟨156, false, (436367/1000000)⟩⟩, ⟨.polynomial 84, [71, 41, 2], ⟨257, true, (413571/1000000)⟩⟩]
def state44 : List Endpoint := [⟨257, true, (413571/1000000)⟩, ⟨156, false, (436367/1000000)⟩, ⟨124, true, (163753/200000)⟩, ⟨567, true, (185463/1000000)⟩, ⟨467, true, (188753/1000000)⟩, ⟨37, true, (382857/1000000)⟩, ⟨179, true, (103197/1000000)⟩, ⟨367, false, (19723/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨257, true, (413571/1000000)⟩, ⟨156, false, (436367/1000000)⟩, ⟨124, true, (163753/200000)⟩, ⟨567, true, (185463/1000000)⟩, ⟨467, true, (188753/1000000)⟩, ⟨37, true, (382857/1000000)⟩, ⟨367, false, (19723/200000)⟩, ⟨137, true, (56687/250000)⟩, ⟨347, false, (53769/100000)⟩, ⟨267, false, (154819/1000000)⟩, ⟨257, false, (17701/40000)⟩, ⟨247, false, (527961/1000000)⟩, ⟨126, true, (29029/100000)⟩, ⟨157, true, (117037/1000000)⟩, ⟨146, false, (209243/500000)⟩, ⟨136, false, (133067/500000)⟩, ⟨368, true, (164201/1000000)⟩, ⟨169, false, (34543/100000)⟩, ⟨346, true, (27693/125000)⟩, ⟨126, false, (340627/1000000)⟩, ⟨456, true, (120437/1000000)⟩, ⟨236, true, (52579/500000)⟩, ⟨457, true, (59929/500000)⟩, ⟨13, true, (42359/125000)⟩, ⟨358, true, (42119/250000)⟩, ⟨347, true, (49719/100000)⟩, ⟨267, true, (33777/250000)⟩, ⟨356, true, (175613/1000000)⟩, ⟨136, true, (44253/200000)⟩, ⟨134, false, (107661849/125000000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨38, false, (1116182131/2500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩, ⟨238, true, (93/1000)⟩, ⟨35, true, (2849/4000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 21, 22, 23, 25, 26, 27, 28, 29, 30, 37, 42, 43, 46, 58, 60, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 84, [10, 39, 26], ⟨567, false, (214417/1000000)⟩⟩, ⟨.polynomial 114, [26, 8, 37], ⟨134, true, (408469/500000)⟩⟩, ⟨.polynomial 55, [10, 40, 6], ⟨346, false, (255937/1000000)⟩⟩, ⟨.polynomial 55, [11, 21, 41], ⟨467, false, (111573/500000)⟩⟩, ⟨.polynomial 56, [31, 42, 7], ⟨357, true, (113519/250000)⟩⟩, ⟨.polynomial 58, [33, 21, 39], ⟨138, true, (239233/500000)⟩⟩, ⟨.polynomial 60, [44, 22, 39], ⟨378, true, (350201/1000000)⟩⟩, ⟨.polynomial 62, [43, 11, 42], ⟨146, true, (374753/1000000)⟩⟩]
def state45 : List Endpoint := [⟨146, true, (374753/1000000)⟩, ⟨378, true, (350201/1000000)⟩, ⟨138, true, (239233/500000)⟩, ⟨357, true, (113519/250000)⟩, ⟨467, false, (111573/500000)⟩, ⟨346, false, (255937/1000000)⟩, ⟨134, true, (408469/500000)⟩, ⟨567, false, (214417/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 64, [21, 11, 43], ⟨156, true, (791/2000)⟩⟩, ⟨.polynomial 2, [49, 21, 11, 48, 39], ⟨246, true, (79207/500000)⟩⟩, ⟨.polynomial 3, [53, 34, 52, 51, 41], ⟨235, true, (91727/500000)⟩⟩, ⟨.polynomial 67, [54, 5, 34, 52, 42], ⟨123, true, (681/4000)⟩⟩, ⟨.polynomial 68, [55, 5, 17, 53, 43], ⟨237, true, (30539/200000)⟩⟩, ⟨.polynomial 97, [11, 51, 31, 20, 21], ⟨136, true, (117363/500000)⟩⟩, ⟨.polynomial 115, [2, 6, 16, 0, 43], ⟨126, true, (297211/1000000)⟩⟩, ⟨.polynomial 86, [17, 50, 0, 51, 29], ⟨127, true, (124001/500000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (124001/500000)⟩, ⟨126, true, (297211/1000000)⟩, ⟨136, true, (117363/500000)⟩, ⟨237, true, (30539/200000)⟩, ⟨123, true, (681/4000)⟩, ⟨235, true, (91727/500000)⟩, ⟨246, true, (79207/500000)⟩, ⟨156, true, (791/2000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 116, [37, 8, 6, 2, 13], ⟨126, true, (299261/1000000)⟩⟩, ⟨.polynomial 117, [38, 8, 56, 3, 36], ⟨356, true, (23273/125000)⟩⟩, ⟨.polynomial 118, [39, 53, 1, 56, 33], ⟨267, true, (141323/1000000)⟩⟩, ⟨.polynomial 118, [28, 34, 40, 54, 57], ⟨126, false, (337881/1000000)⟩⟩, ⟨.polynomial 119, [41, 52, 1, 57, 26], ⟨269, true, (116223/500000)⟩⟩, ⟨.polynomial 120, [60, 13, 4, 41, 22], ⟨246, true, (5077/31250)⟩⟩, ⟨.polynomial 121, [0, 57, 3, 14, 18], ⟨126, true, (38131/125000)⟩⟩, ⟨.polynomial 122, [0, 55, 2, 58, 40], ⟨267, true, (144709/1000000)⟩⟩]
def state47 : List Endpoint := [⟨267, true, (144709/1000000)⟩, ⟨126, true, (38131/125000)⟩, ⟨246, true, (5077/31250)⟩, ⟨269, true, (116223/500000)⟩, ⟨126, false, (337881/1000000)⟩, ⟨267, true, (141323/1000000)⟩, ⟨356, true, (23273/125000)⟩, ⟨126, true, (299261/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨267, true, (144709/1000000)⟩, ⟨126, false, (337881/1000000)⟩, ⟨356, true, (23273/125000)⟩, ⟨127, true, (124001/500000)⟩, ⟨237, true, (30539/200000)⟩, ⟨123, true, (681/4000)⟩, ⟨235, true, (91727/500000)⟩, ⟨156, true, (791/2000)⟩, ⟨146, true, (374753/1000000)⟩, ⟨357, true, (113519/250000)⟩, ⟨467, false, (111573/500000)⟩, ⟨134, true, (408469/500000)⟩, ⟨567, false, (214417/1000000)⟩, ⟨257, true, (413571/1000000)⟩, ⟨124, true, (163753/200000)⟩, ⟨367, false, (19723/200000)⟩, ⟨347, false, (53769/100000)⟩, ⟨267, false, (154819/1000000)⟩, ⟨247, false, (527961/1000000)⟩, ⟨136, false, (133067/500000)⟩, ⟨169, false, (34543/100000)⟩, ⟨456, true, (120437/1000000)⟩, ⟨236, true, (52579/500000)⟩, ⟨457, true, (59929/500000)⟩, ⟨125, false, (51228504077/62500000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨245, true, (462473523/2500000000)⟩]
theorem retainChecked48 : references state47 [0, 4, 6, 8, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24, 26, 30, 32, 33, 35, 39, 41, 44, 45, 46, 54, 56, 59, 60, 61, 62, 63, 64] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 101, [2, 26, 29, 7, 12], ⟨136, true, (31537/125000)⟩⟩, ⟨.polynomial 101, [3, 27, 30, 8, 20], ⟨567, true, (50817/250000)⟩⟩, ⟨.polynomial 101, [21, 14, 4, 28, 31], ⟨156, false, (106851/250000)⟩⟩, ⟨.polynomial 123, [5, 28, 31, 1, 18], ⟨569, true, (367277/1000000)⟩⟩, ⟨.polynomial 124, [3, 29, 32, 30, 19], ⟨169, true, (65127/200000)⟩⟩, ⟨.polynomial 125, [26, 0, 13, 1, 2], ⟨469, true, (12931/31250)⟩⟩, ⟨.polynomial 126, [14, 31, 0, 32, 26], ⟨467, true, (212299/1000000)⟩⟩, ⟨.polynomial 127, [14, 32, 3, 33, 27], ⟨567, true, (102681/500000)⟩⟩]
def state48 : List Endpoint := [⟨567, true, (102681/500000)⟩, ⟨467, true, (212299/1000000)⟩, ⟨469, true, (12931/31250)⟩, ⟨169, true, (65127/200000)⟩, ⟨569, true, (367277/1000000)⟩, ⟨156, false, (106851/250000)⟩, ⟨567, true, (50817/250000)⟩, ⟨136, true, (31537/125000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 128, [12, 34, 11, 37, 25], ⟨137, true, (240699/1000000)⟩⟩, ⟨.polynomial 129, [22, 36, 12, 32, 27], ⟨157, true, (129151/1000000)⟩⟩, ⟨.polynomial 130, [23, 36, 10, 0, 22], ⟨127, true, (266543/1000000)⟩⟩, ⟨.polynomial 103, [20, 38, 2, 34, 27], ⟨157, true, (4131/31250)⟩⟩, ⟨.polynomial 131, [28, 24, 41, 35, 5], ⟨357, false, (9811/20000)⟩⟩, ⟨.polynomial 132, [22, 39, 42, 1, 25], ⟨137, true, (63571/250000)⟩⟩, ⟨.polynomial 133, [37, 40, 41, 6, 24], ⟨157, true, (135541/1000000)⟩⟩, ⟨.polynomial 134, [41, 21, 7, 20, 0, 37, 12], ⟨237, true, (155069/1000000)⟩⟩]
def state49 : List Endpoint := [⟨237, true, (155069/1000000)⟩, ⟨157, true, (135541/1000000)⟩, ⟨137, true, (63571/250000)⟩, ⟨357, false, (9811/20000)⟩, ⟨157, true, (4131/31250)⟩, ⟨127, true, (266543/1000000)⟩, ⟨157, true, (129151/1000000)⟩, ⟨137, true, (240699/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 15, [27, 46, 24, 22, 15, 47, 40], ⟨346, true, (233509/1000000)⟩⟩, ⟨.polynomial 135, [0, 6, 10, 22, 46, 31, 18], ⟨347, true, (25827/50000)⟩⟩, ⟨.polynomial 136, [49, 47, 39, 2, 48, 0, 5], ⟨246, true, (171069/1000000)⟩⟩, ⟨.polynomial 88, [20, 35, 27, 3, 0, 5, 48], ⟨124, false, (107611/125000)⟩⟩, ⟨.polynomial 88, [34, 49, 28, 4, 1, 6, 36], ⟨126, true, (66119/200000)⟩⟩, ⟨.polynomial 91, [2, 0, 29], ⟨124, true, (876417/1000000)⟩⟩]
def state50 : List Endpoint := [⟨124, true, (876417/1000000)⟩, ⟨126, true, (66119/200000)⟩, ⟨124, false, (107611/125000)⟩, ⟨246, true, (171069/1000000)⟩, ⟨347, true, (25827/50000)⟩, ⟨346, true, (233509/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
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
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  exact false_of_endpoints (index := areaIndex (2,4,1))
    (l := 0) (u := 2) (low := (876417/1000000)) (high := (107611/125000))
    hstate50 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6))) : False := by
  have hbox := BoundsRppmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppp
