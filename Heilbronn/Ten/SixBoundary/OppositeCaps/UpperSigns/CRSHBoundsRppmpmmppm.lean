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

/-! The scalar contradiction of the CR/SH route BoundsRppmpmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmppm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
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
  exact ht21

def seeds : List Endpoint := [⟨149, false, (463991/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (172007842650061/251000000000000)⟩, ⟨139, false, (173151756926261/251000000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (87694299/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164502561331669/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (70290519349939/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨349, true, (72190898073739/251000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (86497438668331/251000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨39, true, (279/1000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨28, true, (2454549/25100000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (463991/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((463991/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,9) false (173151756926261/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((173151756926261/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (87694299/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((87694299/251000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (10782445027/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((10782445027/15750250000))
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
    cap_seed hs (2,5,8) false (52010313971/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52010313971/63001000000))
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
    cap_seed hs (2,4,5) true (164502561331669/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((164502561331669/251000000000000))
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
    cap_seed hs (0,4,9) true (52010313971/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((52010313971/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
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
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (72190898073739/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-72190898073739/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (86497438668331/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-86497438668331/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (2454549/25100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmpp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-2454549/25100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(-1,[35, 79]), (1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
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
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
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
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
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
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(1,[124, 478]), (-1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    signed_clause hs C39.terms (by simpa [C39.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C40.terms (by simpa [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 76, 28], ⟨69, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [15, 69, 48], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [97, 84, 95, 90, 28], ⟨13, true, (109849/1000000)⟩⟩, ⟨.polynomial 3, [91, 78, 90, 84, 21], ⟨37, true, (28711/250000)⟩⟩, ⟨.polynomial 4, [99, 73, 97, 77, 31], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [74, 71, 73, 72, 20], ⟨126, true, (147379/1000000)⟩⟩, ⟨.polynomial 6, [101, 66, 94, 77, 29], ⟨235, true, (55363/500000)⟩⟩, ⟨.polynomial 7, [2, 69, 78, 70, 11], ⟨234, true, (21567/200000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (21567/200000)⟩, ⟨235, true, (55363/500000)⟩, ⟨126, true, (147379/1000000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (28711/250000)⟩, ⟨13, true, (109849/1000000)⟩, ⟨126, false, (100899/200000)⟩, ⟨69, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 55, 76, 71, 22], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 9, [1, 54, 78, 71, 16], ⟨248, true, (107961/1000000)⟩⟩, ⟨.polynomial 10, [79, 43, 75, 56, 11], ⟨127, true, (120173/1000000)⟩⟩, ⟨.polynomial 11, [74, 51, 69, 62, 16], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [75, 45, 71, 58, 13], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [81, 56, 79, 60, 11], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [97, 51, 88, 63, 33], ⟨489, true, (103239/1000000)⟩⟩, ⟨.polynomial 15, [91, 46, 89, 50, 32], ⟨689, true, (120173/1000000)⟩⟩]
def state1 : List Endpoint := [⟨689, true, (120173/1000000)⟩, ⟨489, true, (103239/1000000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨248, true, (107961/1000000)⟩, ⟨346, true, (107961/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [96, 1, 90, 64, 37], ⟨589, true, (113071/1000000)⟩⟩, ⟨.polynomial 17, [92, 1, 91, 46, 16], ⟨789, true, (109657/1000000)⟩⟩, ⟨.polynomial 18, [88, 97, 69, 109, 87, 99, 30], ⟨47, true, (24299/200000)⟩⟩, ⟨.polynomial 19, [53, 11, 74, 88, 77, 87, 32], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 20, [63, 10, 55, 90, 61, 88, 34], ⟨568, true, (46841/500000)⟩⟩, ⟨.polynomial 21, [111, 76, 95, 93, 110, 77, 29], ⟨36, true, (3789/40000)⟩⟩, ⟨.polynomial 22, [57, 109, 98, 80, 100, 77, 24], ⟨16, true, (28397/250000)⟩⟩, ⟨.polynomial 23, [69, 75, 56, 84, 68, 76, 26], ⟨478, true, (113999/1000000)⟩⟩]
def state2 : List Endpoint := [⟨478, true, (113999/1000000)⟩, ⟨16, true, (28397/250000)⟩, ⟨36, true, (3789/40000)⟩, ⟨568, true, (46841/500000)⟩, ⟨136, true, (27513/200000)⟩, ⟨47, true, (24299/200000)⟩, ⟨789, true, (109657/1000000)⟩, ⟨589, true, (113071/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [112, 70, 105, 87, 20, 75, 46], ⟨357, true, (2668/15625)⟩⟩, ⟨.polynomial 25, [119, 68, 110, 91, 118, 11, 39], ⟨56, true, (64663/500000)⟩⟩, ⟨.polynomial 26, [120, 68, 95, 107, 119, 76, 48], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 27, [110, 65, 12, 108, 101, 77, 48], ⟨578, true, (121241/1000000)⟩⟩, ⟨.polynomial 28, [116, 64, 110, 85, 25, 67, 33], ⟨67, true, (98131/1000000)⟩⟩, ⟨.polynomial 29, [6, 105, 64], ⟨18, true, (74897/250000)⟩⟩, ⟨.polynomial 30, [1, 106, 60], ⟨78, true, (284131/1000000)⟩⟩, ⟨.polynomial 31, [99, 97, 17], ⟨245, true, (288863/1000000)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (288863/1000000)⟩, ⟨78, true, (284131/1000000)⟩, ⟨18, true, (74897/250000)⟩, ⟨67, true, (98131/1000000)⟩, ⟨578, true, (121241/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (64663/500000)⟩, ⟨357, true, (2668/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨245, true, (288863/1000000)⟩, ⟨78, true, (284131/1000000)⟩, ⟨18, true, (74897/250000)⟩, ⟨67, true, (98131/1000000)⟩, ⟨578, true, (121241/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨56, true, (64663/500000)⟩, ⟨357, true, (2668/15625)⟩, ⟨478, true, (113999/1000000)⟩, ⟨16, true, (28397/250000)⟩, ⟨36, true, (3789/40000)⟩, ⟨568, true, (46841/500000)⟩, ⟨136, true, (27513/200000)⟩, ⟨47, true, (24299/200000)⟩, ⟨789, true, (109657/1000000)⟩, ⟨589, true, (113071/1000000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨235, true, (55363/500000)⟩, ⟨126, true, (147379/1000000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (87694299/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (164502561331669/251000000000000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 26, 32, 33, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 61, 62, 64, 65, 66, 67, 68, 72, 74, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 94, 95, 96, 98, 100, 101, 103, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 120, 123, 124, 125, 126, 127] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [35, 19, 56], ⟨247, false, (331661/500000)⟩⟩, ⟨.polynomial 33, [6, 20, 55], ⟨125, true, (5388/15625)⟩⟩, ⟨.polynomial 34, [31, 19, 58], ⟨347, false, (331661/500000)⟩⟩, ⟨.polynomial 35, [23, 68, 58], ⟨347, true, (293961/1000000)⟩⟩, ⟨.polynomial 36, [60, 12, 53], ⟨148, true, (299999/1000000)⟩⟩, ⟨.polynomial 37, [59, 9, 54], ⟨158, true, (307241/1000000)⟩⟩, ⟨.polynomial 38, [55, 54, 20], ⟨189, true, (295657/1000000)⟩⟩, ⟨.polynomial 39, [28], ⟨123, true, (21567/200000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (21567/200000)⟩, ⟨189, true, (295657/1000000)⟩, ⟨158, true, (307241/1000000)⟩, ⟨148, true, (299999/1000000)⟩, ⟨347, true, (293961/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨125, true, (5388/15625)⟩, ⟨247, false, (331661/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [88], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 41, [76], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 30, 92, 20, 89, 17, 70], ⟨567, true, (407/4000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [53, 67, 88, 24, 89, 69, 64], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 66, 89, 91, 98, 81, 35], ⟨267, true, (50331/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 67, 90, 92, 95, 29, 70], ⟨467, true, (120599/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [54, 68, 91, 93, 95, 73, 9], ⟨478, true, (74189/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 26, 90, 21, 104, 37, 87], ⟨236, true, (593/6250)⟩⟩]
def state5 : List Endpoint := [⟨236, true, (593/6250)⟩, ⟨478, true, (74189/500000)⟩, ⟨467, true, (120599/1000000)⟩, ⟨267, true, (50331/500000)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (407/4000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [54, 67, 91, 25, 92, 53], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [55, 68, 92, 26, 100, 78, 76], ⟨456, true, (106731/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [56, 69, 93, 27, 91, 11], ⟨689, true, (12223/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 65, 93, 22, 102, 1, 77], ⟨457, true, (106537/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [3, 66, 94, 23, 93, 1], ⟨789, true, (117053/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,1, true⟩, [57, 3, 90, 91, 92, 19], ⟨126, true, (14741/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [58, 4, 91, 92, 57, 83], ⟨146, false, (610219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [59, 5, 92, 93, 56, 13], ⟨156, false, (644549/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, false, (644549/1000000)⟩, ⟨146, false, (610219/1000000)⟩, ⟨126, true, (14741/100000)⟩, ⟨789, true, (117053/1000000)⟩, ⟨457, true, (106537/1000000)⟩, ⟨689, true, (12223/100000)⟩, ⟨456, true, (106731/1000000)⟩, ⟨69, false, (1297/2000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [59, 81, 2, 94, 69, 65, 100], ⟨69, false, (646659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [60, 82, 3, 95, 56, 49], ⟨169, false, (477343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [25, 12, 13, 96, 98, 92, 89], ⟨368, true, (119077/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [59, 38, 95, 96, 112, 106, 28], ⟨67, true, (114531/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [58, 75, 96, 15, 28, 8, 87], ⟨456, true, (60723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 85, 46, 25, 118, 117, 116], ⟨27, true, (118501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,8, true⟩, [59, 86, 47, 26, 58, 56], ⟨378, false, (570087/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [28, 17, 96, 51, 120, 119, 1], ⟨26, true, (30807/250000)⟩⟩]
def state7 : List Endpoint := [⟨26, true, (30807/250000)⟩, ⟨378, false, (570087/1000000)⟩, ⟨27, true, (118501/1000000)⟩, ⟨456, true, (60723/500000)⟩, ⟨67, true, (114531/1000000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨169, false, (477343/1000000)⟩, ⟨69, false, (646659/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨26, true, (30807/250000)⟩, ⟨378, false, (570087/1000000)⟩, ⟨456, true, (60723/500000)⟩, ⟨67, true, (114531/1000000)⟩, ⟨368, true, (119077/1000000)⟩, ⟨169, false, (477343/1000000)⟩, ⟨69, false, (646659/1000000)⟩, ⟨156, false, (644549/1000000)⟩, ⟨146, false, (610219/1000000)⟩, ⟨789, true, (117053/1000000)⟩, ⟨457, true, (106537/1000000)⟩, ⟨689, true, (12223/100000)⟩, ⟨236, true, (593/6250)⟩, ⟨478, true, (74189/500000)⟩, ⟨467, true, (120599/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (407/4000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (21567/200000)⟩, ⟨158, true, (307241/1000000)⟩, ⟨347, false, (331661/500000)⟩, ⟨18, true, (74897/250000)⟩, ⟨36, true, (3789/40000)⟩, ⟨568, true, (46841/500000)⟩, ⟨136, true, (27513/200000)⟩, ⟨589, true, (113071/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (120173/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (87694299/251000000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 20, 21, 22, 23, 24, 26, 29, 34, 42, 43, 44, 47, 50, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 90, 91, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 119, 120, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [21, 14, 66, 29, 19, 71, 28], ⟨126, true, (7681/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [2, 53, 5, 67, 19, 78, 23], ⟨16, true, (39261/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 59, 16, 62, 87, 86, 2], ⟨27, true, (62977/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [11, 60, 17, 63, 71, 28], ⟨137, true, (63367/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [36, 58, 17, 64, 40, 71], ⟨347, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [37, 59, 18, 65, 40, 38], ⟨378, false, (562711/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [13, 63, 22, 65, 89, 24, 29], ⟨37, true, (93743/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [12, 58, 60, 64, 27, 31, 33], ⟨578, true, (69533/500000)⟩⟩]
def state8 : List Endpoint := [⟨578, true, (69533/500000)⟩, ⟨37, true, (93743/500000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨137, true, (63367/500000)⟩, ⟨27, true, (62977/500000)⟩, ⟨16, true, (39261/250000)⟩, ⟨126, true, (7681/40000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [8, 89, 78], ⟨24, true, (77307/250000)⟩⟩, ⟨.polynomial 43, [2, 83, 73], ⟨39, true, (186743/500000)⟩⟩, ⟨.polynomial 44, [88, 84, 25], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 45, [9, 86, 67], ⟨18, true, (85761/250000)⟩⟩, ⟨.polynomial 46, [15, 86, 63], ⟨69, true, (300531/1000000)⟩⟩, ⟨.polynomial 47, [83, 82, 15], ⟨245, true, (153723/500000)⟩⟩, ⟨.polynomial 1, [56, 84, 13], ⟨146, false, (59147/100000)⟩⟩, ⟨.polynomial 48, [40, 19, 71], ⟨138, true, (174821/500000)⟩⟩]
def state9 : List Endpoint := [⟨138, true, (174821/500000)⟩, ⟨146, false, (59147/100000)⟩, ⟨245, true, (153723/500000)⟩, ⟨69, true, (300531/1000000)⟩, ⟨18, true, (85761/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨39, true, (186743/500000)⟩, ⟨24, true, (77307/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [12, 80, 69], ⟨139, true, (156367/500000)⟩⟩, ⟨.polynomial 50, [83, 21, 69], ⟨378, true, (305077/1000000)⟩⟩, ⟨.polynomial 51, [22, 83, 29], ⟨389, true, (334307/1000000)⟩⟩, ⟨.polynomial 52, [79, 33, 76], ⟨146, true, (306599/1000000)⟩⟩, ⟨.polynomial 53, [80, 33, 74], ⟨148, true, (167189/500000)⟩⟩, ⟨.polynomial 54, [80, 37, 78], ⟨156, true, (1151/4000)⟩⟩, ⟨.polynomial 55, [81, 14, 76], ⟨158, true, (162533/500000)⟩⟩, ⟨.polynomial 56, [77, 76, 32], ⟨189, true, (303053/1000000)⟩⟩]
def state10 : List Endpoint := [⟨189, true, (303053/1000000)⟩, ⟨158, true, (162533/500000)⟩, ⟨156, true, (1151/4000)⟩, ⟨148, true, (167189/500000)⟩, ⟨146, true, (306599/1000000)⟩, ⟨389, true, (334307/1000000)⟩, ⟨378, true, (305077/1000000)⟩, ⟨139, true, (156367/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [110, 92, 42, 54, 73], ⟨123, true, (22903/200000)⟩⟩, ⟨.polynomial 58, [111, 6, 15, 97, 73], ⟨239, true, (24919/200000)⟩⟩, ⟨.polynomial 7, [1, 93, 98, 94, 59], ⟨234, true, (108973/1000000)⟩⟩, ⟨.polynomial 8, [0, 7, 97, 95, 69], ⟨346, true, (22351/200000)⟩⟩, ⟨.polynomial 9, [1, 7, 99, 95, 64], ⟨248, true, (115209/1000000)⟩⟩, ⟨.polynomial 59, [91, 56, 90, 8, 46], ⟨489, true, (8497/62500)⟩⟩, ⟨.polynomial 60, [101, 87, 29, 90, 15], ⟨127, true, (69657/500000)⟩⟩, ⟨.polynomial 15, [106, 7, 104, 87, 75], ⟨689, true, (123143/1000000)⟩⟩]
def state11 : List Endpoint := [⟨689, true, (123143/1000000)⟩, ⟨127, true, (69657/500000)⟩, ⟨489, true, (8497/62500)⟩, ⟨248, true, (115209/1000000)⟩, ⟨346, true, (22351/200000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨239, true, (24919/200000)⟩, ⟨123, true, (22903/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [21, 2, 105, 93, 78], ⟨589, true, (127909/1000000)⟩⟩, ⟨.polynomial 17, [107, 1, 106, 84, 39], ⟨789, true, (58759/500000)⟩⟩, ⟨.polynomial 61, [99, 25, 21, 7, 24, 104, 75], ⟨36, true, (109803/1000000)⟩⟩, ⟨.polynomial 19, [90, 8, 100, 106, 18, 105, 76], ⟨136, true, (70753/500000)⟩⟩, ⟨.polynomial 20, [14, 7, 92, 22, 13, 106, 78], ⟨568, true, (20987/200000)⟩⟩, ⟨.polynomial 62, [16, 49, 21, 107, 104, 36, 73], ⟨268, true, (93669/1000000)⟩⟩, ⟨.polynomial 24, [121, 98, 116, 106, 31, 101, 85], ⟨357, true, (182667/1000000)⟩⟩, ⟨.polynomial 27, [119, 54, 9, 117, 112, 49, 85], ⟨578, true, (144069/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (144069/1000000)⟩, ⟨357, true, (182667/1000000)⟩, ⟨268, true, (93669/1000000)⟩, ⟨568, true, (20987/200000)⟩, ⟨136, true, (70753/500000)⟩, ⟨36, true, (109803/1000000)⟩, ⟨789, true, (58759/500000)⟩, ⟨589, true, (127909/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, true, (144069/1000000)⟩, ⟨357, true, (182667/1000000)⟩, ⟨268, true, (93669/1000000)⟩, ⟨568, true, (20987/200000)⟩, ⟨136, true, (70753/500000)⟩, ⟨36, true, (109803/1000000)⟩, ⟨789, true, (58759/500000)⟩, ⟨589, true, (127909/1000000)⟩, ⟨127, true, (69657/500000)⟩, ⟨346, true, (22351/200000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨239, true, (24919/200000)⟩, ⟨123, true, (22903/200000)⟩, ⟨148, true, (167189/500000)⟩, ⟨146, true, (306599/1000000)⟩, ⟨378, true, (305077/1000000)⟩, ⟨146, false, (59147/100000)⟩, ⟨245, true, (153723/500000)⟩, ⟨18, true, (85761/250000)⟩, ⟨24, true, (77307/250000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨27, true, (62977/500000)⟩, ⟨16, true, (39261/250000)⟩, ⟨126, true, (7681/40000)⟩, ⟨26, true, (30807/250000)⟩, ⟨456, true, (60723/500000)⟩, ⟨69, false, (646659/1000000)⟩, ⟨457, true, (106537/1000000)⟩, ⟨567, true, (407/4000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 19, 20, 22, 25, 26, 28, 31, 34, 35, 37, 38, 39, 40, 42, 46, 50, 56, 57, 58, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [82, 56, 78, 65, 31, 29, 34], ⟨67, true, (7429/62500)⟩⟩, ⟨.polynomial 30, [0, 75, 52], ⟨78, true, (9527/31250)⟩⟩, ⟨.polynomial 63, [1, 75, 52], ⟨69, true, (9527/31250)⟩⟩, ⟨.polynomial 32, [44, 11, 62], ⟨247, false, (644181/1000000)⟩⟩, ⟨.polynomial 37, [62, 4, 57], ⟨158, true, (330069/1000000)⟩⟩, ⟨.polynomial 38, [58, 57, 11], ⟨189, true, (151759/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [54, 15, 86, 11, 83, 7, 34], ⟨567, true, (10489/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [51, 65, 83, 84, 32, 75, 31], ⟨267, true, (111213/1000000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (111213/1000000)⟩, ⟨567, true, (10489/100000)⟩, ⟨189, true, (151759/500000)⟩, ⟨158, true, (330069/1000000)⟩, ⟨247, false, (644181/1000000)⟩, ⟨69, true, (9527/31250)⟩, ⟨78, true, (9527/31250)⟩, ⟨67, true, (7429/62500)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 66, 84, 85, 88, 34, 22], ⟨467, true, (63553/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 67, 85, 86, 88, 70, 22], ⟨478, true, (76611/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [53, 65, 84, 33, 82, 4], ⟨689, true, (123201/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [38, 61, 84, 10, 92, 37, 71], ⟨457, true, (27173/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [39, 62, 85, 11, 84, 1], ⟨789, true, (58763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [55, 2, 10, 87, 97, 84, 24], ⟨236, true, (3011/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [55, 28, 38, 83, 63, 59, 89], ⟨69, false, (159651/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [56, 29, 39, 84, 54, 45], ⟨156, false, (63343/100000)⟩⟩]
def state14 : List Endpoint := [⟨156, false, (63343/100000)⟩, ⟨69, false, (159651/250000)⟩, ⟨236, true, (3011/31250)⟩, ⟨789, true, (58763/500000)⟩, ⟨457, true, (27173/250000)⟩, ⟨689, true, (123201/1000000)⟩, ⟨478, true, (76611/500000)⟩, ⟨467, true, (63553/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [57, 30, 40, 85, 53, 48], ⟨169, false, (472953/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [13, 8, 9, 86, 88, 83, 32], ⟨368, true, (123617/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [56, 21, 20, 86, 40, 95, 16], ⟨67, true, (24211/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [55, 70, 21, 11, 36, 7, 80], ⟨456, true, (124279/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [41, 11, 85, 29, 104, 39, 42], ⟨26, true, (129687/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [42, 12, 86, 30, 33, 91, 29], ⟨126, true, (201891/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [42, 73, 4, 87, 53, 98, 40], ⟨16, true, (33013/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [39, 79, 14, 82, 42, 106, 2], ⟨27, true, (132767/1000000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (132767/1000000)⟩, ⟨16, true, (33013/200000)⟩, ⟨126, true, (201891/1000000)⟩, ⟨26, true, (129687/1000000)⟩, ⟨456, true, (124279/1000000)⟩, ⟨67, true, (24211/200000)⟩, ⟨368, true, (123617/1000000)⟩, ⟨169, false, (472953/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [40, 80, 15, 83, 91, 28], ⟨137, true, (131371/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [9, 81, 18, 83, 107, 56, 30], ⟨37, true, (40079/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [9, 76, 78, 82, 21, 29, 33], ⟨578, true, (76861/500000)⟩⟩, ⟨.polynomial 42, [6, 107, 96], ⟨24, true, (315687/1000000)⟩⟩, ⟨.polynomial 43, [2, 101, 91], ⟨39, true, (77279/200000)⟩⟩, ⟨.polynomial 45, [6, 103, 84], ⟨18, true, (70213/200000)⟩⟩, ⟨.polynomial 46, [11, 103, 80], ⟨69, true, (61411/200000)⟩⟩, ⟨.polynomial 64, [12, 105, 82], ⟨78, true, (61411/200000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (61411/200000)⟩, ⟨69, true, (61411/200000)⟩, ⟨18, true, (70213/200000)⟩, ⟨39, true, (77279/200000)⟩, ⟨24, true, (315687/1000000)⟩, ⟨578, true, (76861/500000)⟩, ⟨37, true, (40079/200000)⟩, ⟨137, true, (131371/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, true, (61411/200000)⟩, ⟨69, true, (61411/200000)⟩, ⟨18, true, (70213/200000)⟩, ⟨39, true, (77279/200000)⟩, ⟨24, true, (315687/1000000)⟩, ⟨578, true, (76861/500000)⟩, ⟨37, true, (40079/200000)⟩, ⟨137, true, (131371/1000000)⟩, ⟨27, true, (132767/1000000)⟩, ⟨16, true, (33013/200000)⟩, ⟨126, true, (201891/1000000)⟩, ⟨26, true, (129687/1000000)⟩, ⟨456, true, (124279/1000000)⟩, ⟨67, true, (24211/200000)⟩, ⟨368, true, (123617/1000000)⟩, ⟨69, false, (159651/250000)⟩, ⟨236, true, (3011/31250)⟩, ⟨789, true, (58763/500000)⟩, ⟨457, true, (27173/250000)⟩, ⟨689, true, (123201/1000000)⟩, ⟨478, true, (76611/500000)⟩, ⟨467, true, (63553/500000)⟩, ⟨567, true, (10489/100000)⟩, ⟨136, true, (70753/500000)⟩, ⟨234, true, (108973/1000000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 25, 36, 42, 52, 53, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [65, 64, 12], ⟨245, true, (310279/1000000)⟩⟩, ⟨.polynomial 1, [38, 66, 11], ⟨146, false, (145401/250000)⟩⟩, ⟨.polynomial 48, [25, 16, 53], ⟨138, true, (358123/1000000)⟩⟩, ⟨.polynomial 49, [10, 62, 51], ⟨139, true, (317371/1000000)⟩⟩, ⟨.polynomial 50, [65, 18, 51], ⟨378, true, (309617/1000000)⟩⟩, ⟨.polynomial 51, [19, 65, 24], ⟨389, true, (169909/500000)⟩⟩, ⟨.polynomial 52, [61, 27, 58], ⟨146, true, (156553/500000)⟩⟩, ⟨.polynomial 53, [62, 27, 56], ⟨148, true, (169611/500000)⟩⟩]
def state17 : List Endpoint := [⟨148, true, (169611/500000)⟩, ⟨146, true, (156553/500000)⟩, ⟨389, true, (169909/500000)⟩, ⟨378, true, (309617/1000000)⟩, ⟨139, true, (317371/1000000)⟩, ⟨138, true, (358123/1000000)⟩, ⟨146, false, (145401/250000)⟩, ⟨245, true, (310279/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [62, 30, 60], ⟨156, true, (29089/100000)⟩⟩, ⟨.polynomial 55, [63, 14, 58], ⟨158, true, (169861/500000)⟩⟩, ⟨.polynomial 56, [59, 58, 27], ⟨189, true, (151763/500000)⟩⟩, ⟨.polynomial 57, [90, 74, 39, 35, 55], ⟨123, true, (1149/10000)⟩⟩, ⟨.polynomial 58, [91, 6, 15, 79, 55], ⟨239, true, (127837/1000000)⟩⟩, ⟨.polynomial 7, [1, 75, 80, 76, 43], ⟨234, true, (4361/40000)⟩⟩, ⟨.polynomial 8, [0, 7, 79, 77, 51], ⟨346, true, (112583/1000000)⟩⟩, ⟨.polynomial 9, [1, 7, 81, 77, 46], ⟨248, true, (115831/1000000)⟩⟩]
def state18 : List Endpoint := [⟨248, true, (115831/1000000)⟩, ⟨346, true, (112583/1000000)⟩, ⟨234, true, (4361/40000)⟩, ⟨239, true, (127837/1000000)⟩, ⟨123, true, (1149/10000)⟩, ⟨189, true, (151763/500000)⟩, ⟨158, true, (169861/500000)⟩, ⟨156, true, (29089/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 65, [73, 69, 72, 6, 43], ⟨589, true, (131513/1000000)⟩⟩, ⟨.polynomial 60, [83, 69, 27, 72, 15], ⟨127, true, (28651/200000)⟩⟩, ⟨.polynomial 66, [81, 70, 41, 73, 16], ⟨137, true, (133599/1000000)⟩⟩, ⟨.polynomial 15, [89, 8, 87, 70, 58], ⟨689, true, (61601/500000)⟩⟩, ⟨.polynomial 17, [89, 0, 88, 66, 35], ⟨789, true, (119009/1000000)⟩⟩, ⟨.polynomial 61, [81, 25, 22, 7, 24, 86, 57], ⟨36, true, (112687/1000000)⟩⟩, ⟨.polynomial 19, [72, 8, 82, 88, 18, 87, 58], ⟨136, true, (28403/200000)⟩⟩, ⟨.polynomial 20, [14, 7, 74, 22, 13, 88, 60], ⟨568, true, (107409/1000000)⟩⟩]
def state19 : List Endpoint := [⟨568, true, (107409/1000000)⟩, ⟨136, true, (28403/200000)⟩, ⟨36, true, (112687/1000000)⟩, ⟨789, true, (119009/1000000)⟩, ⟨689, true, (61601/500000)⟩, ⟨137, true, (133599/1000000)⟩, ⟨127, true, (28651/200000)⟩, ⟨589, true, (131513/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [16, 40, 21, 89, 86, 34, 55], ⟨268, true, (9671/100000)⟩⟩, ⟨.polynomial 24, [102, 80, 98, 88, 31, 83, 67], ⟨357, true, (11549/62500)⟩⟩, ⟨.polynomial 32, [63, 8, 81], ⟨247, false, (8003/12500)⟩⟩, ⟨.polynomial 35, [12, 88, 48], ⟨347, true, (332689/1000000)⟩⟩, ⟨.polynomial 38, [77, 76, 7], ⟨189, true, (305009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [73, 14, 104, 7, 102, 3, 47], ⟨567, true, (105469/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [70, 84, 102, 103, 41, 94, 40], ⟨267, true, (113513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [71, 85, 103, 104, 106, 43, 24], ⟨467, true, (64211/500000)⟩⟩]
def state20 : List Endpoint := [⟨467, true, (64211/500000)⟩, ⟨267, true, (113513/1000000)⟩, ⟨567, true, (105469/1000000)⟩, ⟨189, true, (305009/1000000)⟩, ⟨347, true, (332689/1000000)⟩, ⟨247, false, (8003/12500)⟩, ⟨357, true, (11549/62500)⟩, ⟨268, true, (9671/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 86, 104, 105, 106, 89, 24], ⟨478, true, (9619/62500)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [72, 84, 103, 42, 101, 4], ⟨689, true, (24677/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [49, 80, 103, 47, 110, 46, 90], ⟨457, true, (109303/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [50, 81, 104, 48, 103, 1], ⟨789, true, (23807/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [74, 2, 37, 106, 115, 103, 23], ⟨236, true, (12087/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [74, 30, 47, 102, 82, 78, 108], ⟨69, false, (127341/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [75, 31, 48, 103, 73, 65], ⟨156, false, (627427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [76, 32, 49, 104, 72, 68], ⟨169, false, (235991/500000)⟩⟩]
def state21 : List Endpoint := [⟨169, false, (235991/500000)⟩, ⟨156, false, (627427/1000000)⟩, ⟨69, false, (127341/200000)⟩, ⟨236, true, (12087/125000)⟩, ⟨789, true, (23807/200000)⟩, ⟨457, true, (109303/1000000)⟩, ⟨689, true, (24677/200000)⟩, ⟨478, true, (9619/62500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨169, false, (235991/500000)⟩, ⟨156, false, (627427/1000000)⟩, ⟨69, false, (127341/200000)⟩, ⟨236, true, (12087/125000)⟩, ⟨789, true, (23807/200000)⟩, ⟨457, true, (109303/1000000)⟩, ⟨689, true, (24677/200000)⟩, ⟨478, true, (9619/62500)⟩, ⟨467, true, (64211/500000)⟩, ⟨267, true, (113513/1000000)⟩, ⟨567, true, (105469/1000000)⟩, ⟨347, true, (332689/1000000)⟩, ⟨247, false, (8003/12500)⟩, ⟨268, true, (9671/100000)⟩, ⟨568, true, (107409/1000000)⟩, ⟨136, true, (28403/200000)⟩, ⟨36, true, (112687/1000000)⟩, ⟨137, true, (133599/1000000)⟩, ⟨127, true, (28651/200000)⟩, ⟨589, true, (131513/1000000)⟩, ⟨346, true, (112583/1000000)⟩, ⟨234, true, (4361/40000)⟩, ⟨123, true, (1149/10000)⟩, ⟨158, true, (169861/500000)⟩, ⟨378, true, (309617/1000000)⟩, ⟨146, false, (145401/250000)⟩, ⟨245, true, (310279/1000000)⟩, ⟨78, true, (61411/200000)⟩, ⟨18, true, (70213/200000)⟩, ⟨24, true, (315687/1000000)⟩, ⟨27, true, (132767/1000000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 21, 22, 23, 25, 26, 28, 30, 35, 38, 39, 40, 42, 44, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [12, 8, 9, 71, 73, 68, 24], ⟨368, true, (24893/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [41, 15, 14, 71, 31, 80, 28], ⟨67, true, (122287/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [40, 55, 15, 11, 28, 7, 65], ⟨456, true, (124819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 64, 20, 14, 24, 46], ⟨247, false, (638327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [36, 12, 71, 24, 88, 33, 34], ⟨26, true, (65919/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [37, 13, 72, 25, 27, 77, 23], ⟨126, true, (20287/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [37, 59, 5, 73, 40, 84, 34], ⟨16, true, (166391/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [32, 65, 15, 68, 36, 90, 2], ⟨27, true, (67409/500000)⟩⟩]
def state22 : List Endpoint := [⟨27, true, (67409/500000)⟩, ⟨16, true, (166391/1000000)⟩, ⟨126, true, (20287/100000)⟩, ⟨26, true, (65919/500000)⟩, ⟨247, false, (638327/1000000)⟩, ⟨456, true, (124819/1000000)⟩, ⟨67, true, (122287/1000000)⟩, ⟨368, true, (24893/200000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [33, 66, 16, 69, 77, 23], ⟨137, true, (1671/12500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [10, 67, 19, 69, 91, 43, 25], ⟨37, true, (20339/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [10, 62, 64, 68, 33, 24, 29], ⟨578, true, (157933/1000000)⟩⟩, ⟨.polynomial 42, [6, 91, 82], ⟨24, true, (158919/500000)⟩⟩, ⟨.polynomial 43, [2, 87, 77], ⟨39, true, (38939/100000)⟩⟩, ⟨.polynomial 45, [6, 89, 70], ⟨18, true, (352391/1000000)⟩⟩, ⟨.polynomial 46, [12, 89, 66], ⟨69, true, (308287/1000000)⟩⟩, ⟨.polynomial 64, [13, 91, 68], ⟨78, true, (308287/1000000)⟩⟩]
def state23 : List Endpoint := [⟨78, true, (308287/1000000)⟩, ⟨69, true, (308287/1000000)⟩, ⟨18, true, (352391/1000000)⟩, ⟨39, true, (38939/100000)⟩, ⟨24, true, (158919/500000)⟩, ⟨578, true, (157933/1000000)⟩, ⟨37, true, (20339/100000)⟩, ⟨137, true, (1671/12500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [87, 86, 13], ⟨245, true, (310819/1000000)⟩⟩, ⟨.polynomial 1, [60, 88, 11], ⟨146, false, (929/1600)⟩⟩, ⟨.polynomial 48, [33, 17, 75], ⟨138, true, (8987/25000)⟩⟩, ⟨.polynomial 49, [10, 84, 73], ⟨139, true, (999/3125)⟩⟩, ⟨.polynomial 50, [87, 19, 73], ⟨378, true, (62093/200000)⟩⟩, ⟨.polynomial 51, [20, 87, 27], ⟨389, true, (6817/20000)⟩⟩, ⟨.polynomial 52, [83, 30, 80], ⟨146, true, (157211/500000)⟩⟩, ⟨.polynomial 53, [84, 30, 78], ⟨148, true, (5311/15625)⟩⟩]
def state24 : List Endpoint := [⟨148, true, (5311/15625)⟩, ⟨146, true, (157211/500000)⟩, ⟨389, true, (6817/20000)⟩, ⟨378, true, (62093/200000)⟩, ⟨139, true, (999/3125)⟩, ⟨138, true, (8987/25000)⟩, ⟨146, false, (929/1600)⟩, ⟨245, true, (310819/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 54, [84, 34, 82], ⟨156, true, (291469/1000000)⟩⟩, ⟨.polynomial 55, [85, 14, 80], ⟨158, true, (343933/1000000)⟩⟩, ⟨.polynomial 56, [81, 80, 30], ⟨189, true, (61007/200000)⟩⟩, ⟨.polynomial 57, [111, 96, 61, 48, 77], ⟨123, true, (114917/1000000)⟩⟩, ⟨.polynomial 58, [112, 6, 15, 101, 77], ⟨239, true, (64273/500000)⟩⟩, ⟨.polynomial 7, [1, 97, 102, 98, 65], ⟨234, true, (109027/1000000)⟩⟩, ⟨.polynomial 8, [0, 7, 101, 99, 73], ⟨346, true, (112747/1000000)⟩⟩, ⟨.polynomial 9, [1, 7, 103, 99, 68], ⟨248, true, (115917/1000000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (115917/1000000)⟩, ⟨346, true, (112747/1000000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨239, true, (64273/500000)⟩, ⟨123, true, (114917/1000000)⟩, ⟨189, true, (61007/200000)⟩, ⟨158, true, (343933/1000000)⟩, ⟨156, true, (291469/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 65, [95, 91, 94, 6, 65], ⟨589, true, (132793/1000000)⟩⟩, ⟨.polynomial 60, [105, 91, 27, 94, 15], ⟨127, true, (143653/1000000)⟩⟩, ⟨.polynomial 66, [103, 92, 49, 95, 16], ⟨137, true, (66953/500000)⟩⟩, ⟨.polynomial 15, [111, 8, 109, 92, 80], ⟨689, true, (30847/250000)⟩⟩, ⟨.polynomial 17, [111, 0, 110, 88, 38], ⟨789, true, (119391/1000000)⟩⟩, ⟨.polynomial 61, [103, 25, 22, 7, 24, 108, 79], ⟨36, true, (113387/1000000)⟩⟩, ⟨.polynomial 19, [94, 8, 104, 110, 18, 109, 80], ⟨136, true, (7113/50000)⟩⟩, ⟨.polynomial 20, [14, 7, 96, 22, 13, 110, 82], ⟨568, true, (108019/1000000)⟩⟩]
def state26 : List Endpoint := [⟨568, true, (108019/1000000)⟩, ⟨136, true, (7113/50000)⟩, ⟨36, true, (113387/1000000)⟩, ⟨789, true, (119391/1000000)⟩, ⟨689, true, (30847/250000)⟩, ⟨137, true, (66953/500000)⟩, ⟨127, true, (143653/1000000)⟩, ⟨589, true, (132793/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨568, true, (108019/1000000)⟩, ⟨136, true, (7113/50000)⟩, ⟨36, true, (113387/1000000)⟩, ⟨789, true, (119391/1000000)⟩, ⟨137, true, (66953/500000)⟩, ⟨127, true, (143653/1000000)⟩, ⟨589, true, (132793/1000000)⟩, ⟨248, true, (115917/1000000)⟩, ⟨346, true, (112747/1000000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨239, true, (64273/500000)⟩, ⟨123, true, (114917/1000000)⟩, ⟨158, true, (343933/1000000)⟩, ⟨148, true, (5311/15625)⟩, ⟨146, true, (157211/500000)⟩, ⟨378, true, (62093/200000)⟩, ⟨138, true, (8987/25000)⟩, ⟨146, false, (929/1600)⟩, ⟨245, true, (310819/1000000)⟩, ⟨78, true, (308287/1000000)⟩, ⟨69, true, (308287/1000000)⟩, ⟨18, true, (352391/1000000)⟩, ⟨24, true, (158919/500000)⟩, ⟨37, true, (20339/100000)⟩, ⟨27, true, (67409/500000)⟩, ⟨16, true, (166391/1000000)⟩, ⟨126, true, (20287/100000)⟩, ⟨26, true, (65919/500000)⟩, ⟨247, false, (638327/1000000)⟩, ⟨456, true, (124819/1000000)⟩, ⟨67, true, (122287/1000000)⟩, ⟨69, false, (127341/200000)⟩, ⟨236, true, (12087/125000)⟩, ⟨457, true, (109303/1000000)⟩, ⟨467, true, (64211/500000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33, 34, 35, 36, 37, 38, 42, 43, 45, 48, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 62, [13, 32, 16, 75, 72, 26, 41], ⟨268, true, (48583/500000)⟩⟩, ⟨.polynomial 24, [87, 66, 84, 74, 24, 69, 53], ⟨357, true, (46319/250000)⟩⟩, ⟨.polynomial 35, [10, 73, 36], ⟨347, true, (334169/1000000)⟩⟩, ⟨.polynomial 38, [62, 61, 6], ⟨189, true, (305391/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [58, 12, 88, 6, 87, 2, 37], ⟨567, true, (52811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [55, 69, 87, 88, 27, 23, 81], ⟨247, true, (182901/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [56, 70, 88, 89, 33, 80, 32], ⟨267, true, (56977/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [57, 71, 89, 90, 91, 36, 21], ⟨467, true, (32171/250000)⟩⟩]
def state27 : List Endpoint := [⟨467, true, (32171/250000)⟩, ⟨267, true, (56977/500000)⟩, ⟨247, true, (182901/500000)⟩, ⟨567, true, (52811/500000)⟩, ⟨189, true, (305391/1000000)⟩, ⟨347, true, (334169/1000000)⟩, ⟨357, true, (46319/250000)⟩, ⟨268, true, (48583/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [57, 69, 88, 33, 86, 4], ⟨689, true, (15429/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [40, 65, 88, 39, 94, 38, 75], ⟨457, true, (10943/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 8,9, false⟩, [41, 66, 89, 40, 88, 1], ⟨789, true, (119397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 2, 31, 91, 99, 88, 21], ⟨236, true, (96771/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [59, 26, 38, 87, 67, 63, 93], ⟨69, false, (636321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [60, 27, 39, 88, 58, 50], ⟨156, false, (626831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [61, 28, 40, 89, 57, 53], ⟨169, false, (235943/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [62, 80, 20, 9, 22, 28], ⟨478, true, (154157/1000000)⟩⟩]
def state28 : List Endpoint := [⟨478, true, (154157/1000000)⟩, ⟨169, false, (235943/500000)⟩, ⟨156, false, (626831/1000000)⟩, ⟨69, false, (636321/1000000)⟩, ⟨236, true, (96771/1000000)⟩, ⟨789, true, (119397/1000000)⟩, ⟨457, true, (10943/100000)⟩, ⟨689, true, (15429/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [44, 8, 9, 91, 93, 88, 31], ⟨368, true, (124683/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [61, 17, 16, 91, 41, 100, 36], ⟨67, true, (30681/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [60, 75, 17, 11, 36, 8, 85], ⟨456, true, (62461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [60, 84, 23, 16, 28, 66], ⟨247, false, (31901/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [56, 12, 91, 28, 108, 42, 44], ⟨26, true, (132513/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [57, 13, 92, 29, 32, 97, 26], ⟨126, true, (101479/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [57, 79, 5, 93, 60, 104, 43], ⟨16, true, (16661/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [40, 85, 15, 88, 45, 110, 2], ⟨27, true, (135341/1000000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (135341/1000000)⟩, ⟨16, true, (16661/100000)⟩, ⟨126, true, (101479/500000)⟩, ⟨26, true, (132513/1000000)⟩, ⟨247, false, (31901/50000)⟩, ⟨456, true, (62461/500000)⟩, ⟨67, true, (30681/250000)⟩, ⟨368, true, (124683/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨27, true, (135341/1000000)⟩, ⟨16, true, (16661/100000)⟩, ⟨126, true, (101479/500000)⟩, ⟨26, true, (132513/1000000)⟩, ⟨247, false, (31901/50000)⟩, ⟨456, true, (62461/500000)⟩, ⟨67, true, (30681/250000)⟩, ⟨368, true, (124683/1000000)⟩, ⟨478, true, (154157/1000000)⟩, ⟨169, false, (235943/500000)⟩, ⟨156, false, (626831/1000000)⟩, ⟨69, false, (636321/1000000)⟩, ⟨236, true, (96771/1000000)⟩, ⟨789, true, (119397/1000000)⟩, ⟨457, true, (10943/100000)⟩, ⟨689, true, (15429/125000)⟩, ⟨467, true, (32171/250000)⟩, ⟨247, true, (182901/500000)⟩, ⟨567, true, (52811/500000)⟩, ⟨568, true, (108019/1000000)⟩, ⟨136, true, (7113/50000)⟩, ⟨36, true, (113387/1000000)⟩, ⟨589, true, (132793/1000000)⟩, ⟨234, true, (109027/1000000)⟩, ⟨158, true, (343933/1000000)⟩, ⟨146, false, (929/1600)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 24, 25, 26, 30, 33, 36, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [25, 53, 16, 56, 64, 20], ⟨137, true, (26789/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [11, 54, 19, 56, 78, 30, 22], ⟨37, true, (40799/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 49, 51, 55, 26, 21, 24], ⟨578, true, (31879/200000)⟩⟩, ⟨.polynomial 42, [6, 78, 69], ⟨24, true, (318513/1000000)⟩⟩, ⟨.polynomial 43, [2, 74, 64], ⟨39, true, (77999/200000)⟩⟩, ⟨.polynomial 45, [6, 76, 57], ⟨18, true, (35261/100000)⟩⟩, ⟨.polynomial 46, [12, 76, 53], ⟨69, true, (77181/250000)⟩⟩, ⟨.polynomial 64, [13, 78, 55], ⟨78, true, (77181/250000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (77181/250000)⟩, ⟨69, true, (77181/250000)⟩, ⟨18, true, (35261/100000)⟩, ⟨39, true, (77999/200000)⟩, ⟨24, true, (318513/1000000)⟩, ⟨578, true, (31879/200000)⟩, ⟨37, true, (40799/200000)⟩, ⟨137, true, (26789/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 47, [74, 73, 13], ⟨245, true, (155461/500000)⟩⟩, ⟨.polynomial 1, [47, 75, 11], ⟨146, false, (580537/1000000)⟩⟩, ⟨.polynomial 48, [30, 17, 62], ⟨138, true, (359943/1000000)⟩⟩, ⟨.polynomial 49, [10, 71, 60], ⟨139, true, (63989/200000)⟩⟩, ⟨.polynomial 50, [74, 19, 60], ⟨378, true, (310683/1000000)⟩⟩, ⟨.polynomial 51, [20, 74, 28], ⟨389, true, (68223/200000)⟩⟩, ⟨.polynomial 52, [70, 30, 67], ⟨146, true, (78671/250000)⟩⟩, ⟨.polynomial 53, [71, 23, 65], ⟨148, true, (340157/1000000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (340157/1000000)⟩, ⟨146, true, (78671/250000)⟩, ⟨389, true, (68223/200000)⟩, ⟨378, true, (310683/1000000)⟩, ⟨139, true, (63989/200000)⟩, ⟨138, true, (359943/1000000)⟩, ⟨146, false, (580537/1000000)⟩, ⟨245, true, (155461/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [71, 34, 69], ⟨156, true, (145811/500000)⟩⟩, ⟨.polynomial 55, [72, 14, 67], ⟨158, true, (69079/200000)⟩⟩, ⟨.polynomial 56, [68, 67, 31], ⟨189, true, (305397/1000000)⟩⟩, ⟨.polynomial 57, [98, 83, 48, 42, 64], ⟨123, true, (57459/500000)⟩⟩, ⟨.polynomial 58, [99, 6, 15, 88, 64], ⟨239, true, (128699/1000000)⟩⟩, ⟨.polynomial 7, [1, 84, 89, 85, 52], ⟨234, true, (27257/250000)⟩⟩, ⟨.polynomial 8, [0, 7, 88, 86, 60], ⟨346, true, (5639/50000)⟩⟩, ⟨.polynomial 9, [1, 7, 90, 86, 55], ⟨248, true, (115949/1000000)⟩⟩]
def state32 : List Endpoint := [⟨248, true, (115949/1000000)⟩, ⟨346, true, (5639/50000)⟩, ⟨234, true, (27257/250000)⟩, ⟨239, true, (128699/1000000)⟩, ⟨123, true, (57459/500000)⟩, ⟨189, true, (305397/1000000)⟩, ⟨158, true, (69079/200000)⟩, ⟨156, true, (145811/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 67, [41, 8, 0, 80, 62], ⟨478, true, (77133/500000)⟩⟩, ⟨.polynomial 65, [83, 79, 82, 7, 53], ⟨589, true, (133237/1000000)⟩⟩, ⟨.polynomial 60, [93, 79, 28, 82, 16], ⟨127, true, (143689/1000000)⟩⟩, ⟨.polynomial 66, [91, 80, 47, 83, 17], ⟨137, true, (26793/200000)⟩⟩, ⟨.polynomial 15, [99, 9, 97, 80, 68], ⟨689, true, (123433/1000000)⟩⟩, ⟨.polynomial 17, [99, 0, 98, 76, 40], ⟨789, true, (119469/1000000)⟩⟩, ⟨.polynomial 61, [91, 26, 23, 8, 25, 96, 67], ⟨36, true, (56789/500000)⟩⟩, ⟨.polynomial 19, [82, 9, 92, 98, 19, 97, 68], ⟨136, true, (142289/1000000)⟩⟩]
def state33 : List Endpoint := [⟨136, true, (142289/1000000)⟩, ⟨36, true, (56789/500000)⟩, ⟨789, true, (119469/1000000)⟩, ⟨689, true, (123433/1000000)⟩, ⟨137, true, (26793/200000)⟩, ⟨127, true, (143689/1000000)⟩, ⟨589, true, (133237/1000000)⟩, ⟨478, true, (77133/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 20, [15, 8, 84, 23, 14, 98, 70], ⟨568, true, (13527/125000)⟩⟩, ⟨.polynomial 62, [17, 45, 22, 99, 96, 35, 65], ⟨268, true, (48641/500000)⟩⟩, ⟨.polynomial 24, [111, 90, 108, 98, 32, 93, 77], ⟨357, true, (1483/8000)⟩⟩, ⟨.polynomial 35, [12, 97, 51], ⟨347, true, (5226/15625)⟩⟩, ⟨.polynomial 36, [92, 11, 86], ⟨148, true, (170133/500000)⟩⟩, ⟨.polynomial 38, [87, 86, 7], ⟨189, true, (305469/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [83, 15, 113, 7, 112, 3, 52], ⟨567, true, (52827/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [80, 94, 112, 113, 35, 30, 106], ⟨247, true, (365971/1000000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (365971/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨189, true, (305469/1000000)⟩, ⟨148, true, (170133/500000)⟩, ⟨347, true, (5226/15625)⟩, ⟨357, true, (1483/8000)⟩, ⟨268, true, (48641/500000)⟩, ⟨568, true, (13527/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨247, true, (365971/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨189, true, (305469/1000000)⟩, ⟨148, true, (170133/500000)⟩, ⟨347, true, (5226/15625)⟩, ⟨268, true, (48641/500000)⟩, ⟨568, true, (13527/125000)⟩, ⟨136, true, (142289/1000000)⟩, ⟨36, true, (56789/500000)⟩, ⟨137, true, (26793/200000)⟩, ⟨127, true, (143689/1000000)⟩, ⟨589, true, (133237/1000000)⟩, ⟨248, true, (115949/1000000)⟩, ⟨346, true, (5639/50000)⟩, ⟨234, true, (27257/250000)⟩, ⟨239, true, (128699/1000000)⟩, ⟨123, true, (57459/500000)⟩, ⟨158, true, (69079/200000)⟩, ⟨146, true, (78671/250000)⟩, ⟨378, true, (310683/1000000)⟩, ⟨146, false, (580537/1000000)⟩, ⟨245, true, (155461/500000)⟩, ⟨78, true, (77181/250000)⟩, ⟨69, true, (77181/250000)⟩, ⟨18, true, (35261/100000)⟩, ⟨24, true, (318513/1000000)⟩, ⟨27, true, (135341/1000000)⟩, ⟨16, true, (16661/100000)⟩, ⟨126, true, (101479/500000)⟩, ⟨26, true, (132513/1000000)⟩, ⟨247, false, (31901/50000)⟩, ⟨456, true, (62461/500000)⟩, ⟨67, true, (30681/250000)⟩, ⟨69, false, (636321/1000000)⟩, ⟨378, false, (562711/1000000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (463991/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨129, false, (550227081911/1000000000000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 27, 30, 31, 32, 33, 34, 36, 40, 41, 42, 43, 44, 45, 46, 51, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [48, 61, 79, 80, 29, 71, 28], ⟨267, true, (57031/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [49, 62, 80, 81, 82, 32, 19], ⟨467, true, (25747/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [49, 61, 79, 29, 77, 4], ⟨689, true, (61721/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 57, 79, 35, 85, 34, 66], ⟨457, true, (21891/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [50, 1, 27, 81, 89, 78, 19], ⟨236, true, (96787/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [50, 23, 33, 77, 58, 54, 83], ⟨69, false, (159061/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [51, 24, 34, 78, 49, 42], ⟨156, false, (626777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [52, 25, 35, 79, 48, 45], ⟨169, false, (471877/1000000)⟩⟩]
def state35 : List Endpoint := [⟨169, false, (471877/1000000)⟩, ⟨156, false, (626777/1000000)⟩, ⟨69, false, (159061/250000)⟩, ⟨236, true, (96787/1000000)⟩, ⟨457, true, (21891/200000)⟩, ⟨689, true, (61721/500000)⟩, ⟨467, true, (25747/200000)⟩, ⟨267, true, (57031/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [53, 70, 18, 8, 20, 11], ⟨478, true, (154377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [39, 7, 8, 81, 83, 78, 28], ⟨368, true, (12473/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [52, 16, 15, 81, 36, 90, 32], ⟨67, true, (30713/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [51, 66, 16, 10, 32, 7, 75], ⟨456, true, (62471/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [51, 74, 21, 16, 26, 57], ⟨247, false, (637961/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [48, 11, 81, 26, 98, 38, 39], ⟨26, true, (132703/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [49, 12, 82, 27, 30, 87, 24], ⟨126, true, (101483/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [49, 70, 5, 83, 52, 94, 39], ⟨16, true, (83323/500000)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (83323/500000)⟩, ⟨126, true, (101483/500000)⟩, ⟨26, true, (132703/1000000)⟩, ⟨247, false, (637961/1000000)⟩, ⟨456, true, (62471/500000)⟩, ⟨67, true, (30713/250000)⟩, ⟨368, true, (12473/100000)⟩, ⟨478, true, (154377/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [36, 76, 14, 78, 41, 100, 2], ⟨27, true, (67743/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [37, 77, 15, 79, 87, 24], ⟨137, true, (13397/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [11, 78, 19, 79, 101, 55, 26], ⟨37, true, (102071/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [11, 73, 75, 79, 36, 25, 30], ⟨578, true, (159891/1000000)⟩⟩, ⟨.polynomial 42, [6, 101, 92], ⟨24, true, (318703/1000000)⟩⟩, ⟨.polynomial 43, [2, 97, 87], ⟨39, true, (195071/500000)⟩⟩, ⟨.polynomial 46, [11, 98, 76], ⟨69, true, (77213/250000)⟩⟩, ⟨.polynomial 64, [12, 100, 78], ⟨78, true, (77213/250000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (77213/250000)⟩, ⟨69, true, (77213/250000)⟩, ⟨39, true, (195071/500000)⟩, ⟨24, true, (318703/1000000)⟩, ⟨578, true, (159891/1000000)⟩, ⟨37, true, (102071/500000)⟩, ⟨137, true, (13397/100000)⟩, ⟨27, true, (67743/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨78, true, (77213/250000)⟩, ⟨69, true, (77213/250000)⟩, ⟨39, true, (195071/500000)⟩, ⟨24, true, (318703/1000000)⟩, ⟨578, true, (159891/1000000)⟩, ⟨37, true, (102071/500000)⟩, ⟨137, true, (13397/100000)⟩, ⟨27, true, (67743/500000)⟩, ⟨16, true, (83323/500000)⟩, ⟨126, true, (101483/500000)⟩, ⟨26, true, (132703/1000000)⟩, ⟨247, false, (637961/1000000)⟩, ⟨456, true, (62471/500000)⟩, ⟨67, true, (30713/250000)⟩, ⟨368, true, (12473/100000)⟩, ⟨478, true, (154377/1000000)⟩, ⟨69, false, (159061/250000)⟩, ⟨236, true, (96787/1000000)⟩, ⟨457, true, (21891/200000)⟩, ⟨689, true, (61721/500000)⟩, ⟨467, true, (25747/200000)⟩, ⟨247, true, (365971/1000000)⟩, ⟨567, true, (52827/500000)⟩, ⟨136, true, (142289/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨14, false, (189/251)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 25, 31, 38, 40, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [61, 60, 12], ⟨245, true, (155471/500000)⟩⟩, ⟨.polynomial 1, [35, 62, 10], ⟨146, false, (580529/1000000)⟩⟩, ⟨.polynomial 48, [25, 16, 50], ⟨138, true, (360019/1000000)⟩⟩, ⟨.polynomial 49, [9, 58, 48], ⟨139, true, (31997/100000)⟩⟩, ⟨.polynomial 50, [61, 18, 48], ⟨378, true, (31073/100000)⟩⟩, ⟨.polynomial 51, [19, 61, 24], ⟨389, true, (85293/250000)⟩⟩, ⟨.polynomial 52, [57, 26, 55], ⟨146, true, (62947/200000)⟩⟩, ⟨.polynomial 53, [58, 22, 53], ⟨148, true, (340377/1000000)⟩⟩]
def state38 : List Endpoint := [⟨148, true, (340377/1000000)⟩, ⟨146, true, (62947/200000)⟩, ⟨389, true, (85293/250000)⟩, ⟨378, true, (31073/100000)⟩, ⟨139, true, (31997/100000)⟩, ⟨138, true, (360019/1000000)⟩, ⟨146, false, (580529/1000000)⟩, ⟨245, true, (155471/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [58, 30, 57], ⟨156, true, (145827/500000)⟩⟩, ⟨.polynomial 55, [59, 13, 55], ⟨158, true, (345891/1000000)⟩⟩, ⟨.polynomial 58, [84, 4, 12, 73, 50], ⟨239, true, (25747/200000)⟩⟩, ⟨.polynomial 8, [35, 4, 72, 70, 45], ⟨346, true, (56393/500000)⟩⟩, ⟨.polynomial 9, [36, 4, 74, 70, 41], ⟨248, true, (14497/125000)⟩⟩, ⟨.polynomial 67, [34, 5, 0, 64, 47], ⟨478, true, (77213/500000)⟩⟩, ⟨.polynomial 60, [76, 63, 23, 65, 12], ⟨127, true, (35923/250000)⟩⟩, ⟨.polynomial 66, [74, 64, 38, 66, 13], ⟨137, true, (33493/250000)⟩⟩]
def state39 : List Endpoint := [⟨137, true, (33493/250000)⟩, ⟨127, true, (35923/250000)⟩, ⟨478, true, (77213/500000)⟩, ⟨248, true, (14497/125000)⟩, ⟨346, true, (56393/500000)⟩, ⟨239, true, (25747/200000)⟩, ⟨158, true, (345891/1000000)⟩, ⟨156, true, (145827/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 17, [81, 35, 80, 59, 32], ⟨789, true, (23897/200000)⟩⟩, ⟨.polynomial 61, [73, 20, 18, 41, 19, 78, 50], ⟨36, true, (11363/100000)⟩⟩, ⟨.polynomial 19, [65, 42, 74, 80, 14, 79, 51], ⟨136, true, (142291/1000000)⟩⟩, ⟨.polynomial 20, [10, 6, 67, 18, 9, 80, 53], ⟨568, true, (27071/250000)⟩⟩, ⟨.polynomial 62, [12, 37, 17, 81, 78, 29, 49], ⟨268, true, (97321/1000000)⟩⟩, ⟨.polynomial 24, [93, 72, 90, 80, 26, 75, 60], ⟨357, true, (185399/1000000)⟩⟩, ⟨.polynomial 35, [10, 79, 42], ⟨347, true, (334521/1000000)⟩⟩, ⟨.polynomial 68, [7, 78, 68], ⟨139, true, (79993/250000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (79993/250000)⟩, ⟨347, true, (334521/1000000)⟩, ⟨357, true, (185399/1000000)⟩, ⟨268, true, (97321/1000000)⟩, ⟨568, true, (27071/250000)⟩, ⟨136, true, (142291/1000000)⟩, ⟨36, true, (11363/100000)⟩, ⟨789, true, (23897/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [75, 10, 70], ⟨148, true, (170213/500000)⟩⟩, ⟨.polynomial 38, [71, 70, 8], ⟨189, true, (61097/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [67, 14, 96, 8, 95, 4, 44], ⟨567, true, (105661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 77, 95, 96, 30, 26, 89], ⟨247, true, (91503/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [65, 78, 96, 97, 38, 88, 37], ⟨267, true, (11409/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [66, 79, 97, 98, 99, 41, 22], ⟨467, true, (25749/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 8,9, false⟩, [66, 78, 96, 38, 94, 4], ⟨689, true, (30861/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [47, 74, 96, 44, 102, 43, 83], ⟨457, true, (5473/50000)⟩⟩]
def state41 : List Endpoint := [⟨457, true, (5473/50000)⟩, ⟨689, true, (30861/250000)⟩, ⟨467, true, (25749/200000)⟩, ⟨267, true, (11409/100000)⟩, ⟨247, true, (91503/250000)⟩, ⟨567, true, (105661/1000000)⟩, ⟨189, true, (61097/200000)⟩, ⟨148, true, (170213/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨457, true, (5473/50000)⟩, ⟨689, true, (30861/250000)⟩, ⟨467, true, (25749/200000)⟩, ⟨267, true, (11409/100000)⟩, ⟨247, true, (91503/250000)⟩, ⟨567, true, (105661/1000000)⟩, ⟨148, true, (170213/500000)⟩, ⟨139, true, (79993/250000)⟩, ⟨347, true, (334521/1000000)⟩, ⟨268, true, (97321/1000000)⟩, ⟨568, true, (27071/250000)⟩, ⟨136, true, (142291/1000000)⟩, ⟨36, true, (11363/100000)⟩, ⟨137, true, (33493/250000)⟩, ⟨127, true, (35923/250000)⟩, ⟨248, true, (14497/125000)⟩, ⟨346, true, (56393/500000)⟩, ⟨239, true, (25747/200000)⟩, ⟨146, true, (62947/200000)⟩, ⟨378, true, (31073/100000)⟩, ⟨146, false, (580529/1000000)⟩, ⟨245, true, (155471/500000)⟩, ⟨78, true, (77213/250000)⟩, ⟨69, true, (77213/250000)⟩, ⟨24, true, (318703/1000000)⟩, ⟨27, true, (67743/500000)⟩, ⟨126, true, (101483/500000)⟩, ⟨247, false, (637961/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨123, true, (57459/500000)⟩, ⟨347, false, (1297/2000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨258, false, (52010313971/63001000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (52010313971/63001000000)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨29, false, (143004649/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨35, true, (536009/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 20, 21, 25, 27, 30, 31, 32, 33, 35, 39, 41, 43, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [39, 1, 23, 64, 72, 62, 17], ⟨236, true, (96791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,9, false⟩, [39, 19, 27, 61, 44, 42, 66], ⟨69, false, (636229/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [40, 20, 28, 62, 38, 33], ⟨156, false, (626773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [41, 54, 17, 7, 18, 9], ⟨478, true, (77231/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [31, 6, 7, 64, 66, 61, 23], ⟨368, true, (6237/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [40, 15, 14, 64, 30, 72, 27], ⟨67, true, (122889/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [40, 51, 15, 9, 27, 6, 59], ⟨456, true, (62473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [40, 58, 20, 15, 35, 45], ⟨247, false, (318977/500000)⟩⟩]
def state42 : List Endpoint := [⟨247, false, (318977/500000)⟩, ⟨456, true, (62473/500000)⟩, ⟨67, true, (122889/1000000)⟩, ⟨368, true, (6237/50000)⟩, ⟨478, true, (77231/500000)⟩, ⟨156, false, (626773/1000000)⟩, ⟨69, false, (636229/1000000)⟩, ⟨236, true, (96791/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [38, 10, 64, 24, 80, 32, 33], ⟨26, true, (33189/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [39, 11, 65, 25, 38, 70, 23], ⟨126, true, (202967/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [30, 59, 12, 61, 34, 81, 1], ⟨27, true, (67763/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [8, 60, 16, 61, 81, 43, 23], ⟨37, true, (10209/50000)⟩⟩, ⟨.polynomial 42, [3, 80, 72], ⟨24, true, (79689/250000)⟩⟩, ⟨.polynomial 43, [1, 76, 67], ⟨39, true, (19509/50000)⟩⟩, ⟨.polynomial 46, [8, 77, 58], ⟨69, true, (308889/1000000)⟩⟩, ⟨.polynomial 47, [75, 74, 8], ⟨245, true, (155473/500000)⟩⟩]
def state43 : List Endpoint := [⟨245, true, (155473/500000)⟩, ⟨69, true, (308889/1000000)⟩, ⟨39, true, (19509/50000)⟩, ⟨24, true, (79689/250000)⟩, ⟨37, true, (10209/50000)⟩, ⟨27, true, (67763/500000)⟩, ⟨126, true, (202967/1000000)⟩, ⟨26, true, (33189/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨245, true, (155473/500000)⟩, ⟨69, true, (308889/1000000)⟩, ⟨39, true, (19509/50000)⟩, ⟨24, true, (79689/250000)⟩, ⟨27, true, (67763/500000)⟩, ⟨126, true, (202967/1000000)⟩, ⟨26, true, (33189/250000)⟩, ⟨247, false, (318977/500000)⟩, ⟨456, true, (62473/500000)⟩, ⟨67, true, (122889/1000000)⟩, ⟨368, true, (6237/50000)⟩, ⟨478, true, (77231/500000)⟩, ⟨69, false, (636229/1000000)⟩, ⟨236, true, (96791/1000000)⟩, ⟨689, true, (30861/250000)⟩, ⟨467, true, (25749/200000)⟩, ⟨247, true, (91503/250000)⟩, ⟨139, true, (79993/250000)⟩, ⟨136, true, (142291/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨38, false, (132605579/251000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10941370051/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 23, 27, 44, 46, 49, 50, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 1, [24, 43, 5], ⟨146, false, (36283/62500)⟩⟩, ⟨.polynomial 48, [19, 11, 33], ⟨138, true, (360031/1000000)⟩⟩, ⟨.polynomial 50, [41, 12, 31], ⟨378, true, (15537/50000)⟩⟩, ⟨.polynomial 51, [13, 41, 17], ⟨389, true, (5331/15625)⟩⟩, ⟨.polynomial 52, [39, 19, 37], ⟨146, true, (62949/200000)⟩⟩, ⟨.polynomial 53, [40, 16, 35], ⟨148, true, (170231/500000)⟩⟩, ⟨.polynomial 58, [59, 2, 8, 51, 33], ⟨239, true, (16093/125000)⟩⟩, ⟨.polynomial 8, [26, 2, 50, 48, 31], ⟨346, true, (28197/250000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (28197/250000)⟩, ⟨239, true, (16093/125000)⟩, ⟨148, true, (170231/500000)⟩, ⟨146, true, (62949/200000)⟩, ⟨389, true, (5331/15625)⟩, ⟨378, true, (15537/50000)⟩, ⟨138, true, (360031/1000000)⟩, ⟨146, false, (36283/62500)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 9, [27, 2, 52, 48, 29], ⟨248, true, (57993/500000)⟩⟩, ⟨.polynomial 67, [25, 3, 0, 44, 33], ⟨478, true, (77239/500000)⟩⟩, ⟨.polynomial 60, [54, 43, 15, 45, 9], ⟨127, true, (143693/1000000)⟩⟩, ⟨.polynomial 19, [42, 30, 49, 55, 28, 54, 34], ⟨136, true, (35573/250000)⟩⟩, ⟨.polynomial 62, [6, 25, 10, 55, 52, 17, 33], ⟨268, true, (97333/1000000)⟩⟩, ⟨.polynomial 36, [48, 3, 43], ⟨148, true, (170239/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 48, 62, 63, 17, 14, 58], ⟨247, true, (366023/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [41, 49, 63, 64, 21, 57, 20], ⟨267, true, (114097/1000000)⟩⟩]
def state45 : List Endpoint := [⟨267, true, (114097/1000000)⟩, ⟨247, true, (366023/1000000)⟩, ⟨148, true, (170239/500000)⟩, ⟨268, true, (97333/1000000)⟩, ⟨136, true, (35573/250000)⟩, ⟨127, true, (143693/1000000)⟩, ⟨478, true, (77239/500000)⟩, ⟨248, true, (57993/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [42, 50, 64, 65, 66, 24, 11], ⟨467, true, (128747/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [29, 45, 63, 26, 68, 25, 53], ⟨457, true, (109461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [43, 32, 19, 65, 71, 63, 11], ⟨236, true, (12099/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [43, 54, 8, 4, 10, 5], ⟨478, true, (154489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [27, 3, 4, 63, 65, 60, 17], ⟨368, true, (124741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [43, 50, 8, 5, 21, 3, 58], ⟨456, true, (124947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [42, 5, 61, 14, 75, 25, 26], ⟨26, true, (132771/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [22, 56, 6, 58, 26, 75, 0], ⟨27, true, (135537/1000000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (135537/1000000)⟩, ⟨26, true, (132771/1000000)⟩, ⟨456, true, (124947/1000000)⟩, ⟨368, true, (124741/1000000)⟩, ⟨478, true, (154489/1000000)⟩, ⟨236, true, (12099/125000)⟩, ⟨457, true, (109461/1000000)⟩, ⟨467, true, (128747/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨27, true, (135537/1000000)⟩, ⟨26, true, (132771/1000000)⟩, ⟨456, true, (124947/1000000)⟩, ⟨368, true, (124741/1000000)⟩, ⟨478, true, (154489/1000000)⟩, ⟨236, true, (12099/125000)⟩, ⟨457, true, (109461/1000000)⟩, ⟨467, true, (128747/1000000)⟩, ⟨247, true, (366023/1000000)⟩, ⟨136, true, (35573/250000)⟩, ⟨127, true, (143693/1000000)⟩, ⟨346, true, (28197/250000)⟩, ⟨126, true, (202967/1000000)⟩, ⟨234, true, (27257/250000)⟩, ⟨347, false, (1297/2000)⟩, ⟨134, false, (220/251)⟩, ⟨278, false, (10782445027/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 16, 29, 43, 44, 45, 46, 48, 50, 53, 54, 56, 57, 58, 59, 61, 63, 64, 65, 66, 67, 68, 70, 72, 73, 74, 77] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 42, [1, 35, 30], ⟨24, true, (318771/1000000)⟩⟩, ⟨.polynomial 47, [31, 30, 3], ⟨245, true, (310947/1000000)⟩⟩, ⟨.polynomial 48, [11, 5, 23], ⟨138, true, (360033/1000000)⟩⟩, ⟨.polynomial 52, [27, 10, 25], ⟨146, true, (314747/1000000)⟩⟩, ⟨.polynomial 53, [28, 8, 24], ⟨148, true, (340489/1000000)⟩⟩, ⟨.polynomial 9, [18, 0, 36, 32, 20], ⟨248, true, (11599/100000)⟩⟩, ⟨.polynomial 67, [14, 1, 0, 30, 23], ⟨478, true, (77247/500000)⟩⟩, ⟨.polynomial 62, [2, 12, 4, 37, 34, 19, 22], ⟨268, true, (97337/1000000)⟩⟩]
def state47 : List Endpoint := [⟨268, true, (97337/1000000)⟩, ⟨478, true, (77247/500000)⟩, ⟨248, true, (11599/100000)⟩, ⟨148, true, (340489/1000000)⟩, ⟨146, true, (314747/1000000)⟩, ⟨138, true, (360033/1000000)⟩, ⟨245, true, (310947/1000000)⟩, ⟨24, true, (318771/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 36, [32, 1, 28], ⟨148, true, (170247/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [27, 32, 42, 43, 8, 7, 40], ⟨247, true, (14641/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [28, 33, 43, 44, 11, 39, 22], ⟨267, true, (114099/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [29, 34, 44, 45, 46, 13, 7], ⟨467, true, (32187/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [29, 36, 22, 2, 6, 3], ⟨478, true, (154497/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [29, 32, 5, 2, 11, 19, 38], ⟨456, true, (31237/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [28, 2, 40, 25, 50, 13, 14], ⟨26, true, (5311/40000)⟩⟩, ⟨.polynomial 42, [0, 50, 45], ⟨24, true, (12751/40000)⟩⟩]
def state48 : List Endpoint := [⟨24, true, (12751/40000)⟩, ⟨26, true, (5311/40000)⟩, ⟨456, true, (31237/250000)⟩, ⟨478, true, (154497/1000000)⟩, ⟨467, true, (32187/250000)⟩, ⟨267, true, (114099/1000000)⟩, ⟨247, true, (14641/40000)⟩, ⟨148, true, (170247/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [46, 45, 2], ⟨245, true, (77737/250000)⟩⟩, ⟨.polynomial 52, [41, 5, 39], ⟨146, true, (78687/250000)⟩⟩, ⟨.polynomial 53, [42, 5, 38], ⟨148, true, (340497/1000000)⟩⟩, ⟨.polynomial 9, [32, 0, 50, 46, 34], ⟨248, true, (115991/1000000)⟩⟩, ⟨.polynomial 67, [10, 1, 0, 44, 37], ⟨478, true, (154499/1000000)⟩⟩, ⟨.polynomial 36, [45, 0, 41], ⟨148, true, (340499/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [40, 45, 55, 56, 6, 5, 53], ⟨247, true, (366027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [40, 47, 33, 0, 3, 1], ⟨478, true, (309/2000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (309/2000)⟩, ⟨247, true, (366027/1000000)⟩, ⟨148, true, (340499/1000000)⟩, ⟨478, true, (154499/1000000)⟩, ⟨248, true, (115991/1000000)⟩, ⟨148, true, (340497/1000000)⟩, ⟨146, true, (78687/250000)⟩, ⟨245, true, (77737/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨478, true, (309/2000)⟩, ⟨247, true, (366027/1000000)⟩, ⟨248, true, (115991/1000000)⟩, ⟨146, true, (78687/250000)⟩, ⟨346, true, (28197/250000)⟩, ⟨124, false, (220/251)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨79, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 4, 6, 35, 41, 44, 48, 52, 56] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 53, [7, 0, 6], ⟨148, true, (681/2000)⟩⟩, ⟨.polynomial 67, [2, 0, 3, 8, 6], ⟨478, true, (154501/1000000)⟩⟩, ⟨.polynomial 36, [9, 0, 8], ⟨148, true, (340501/1000000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (340501/1000000)⟩, ⟨478, true, (154501/1000000)⟩, ⟨148, true, (681/2000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-340501/1000000),[])]
def factor2 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-28197/250000),[])]
def factor3 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-78687/250000),[])]
def factor4 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[5]),(-1,[3])]
def factor6 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation7
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation7
def factor7 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation8
def rel : Relation := Relation.quad (3,8,7,1) [6] false
end CoordinateRelation8
def factor8 : Polynomial := [(1,[5, 8]), (-1,[2, 5]), (-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), ((-449/1000),[])]
namespace CoordinateRelation9
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation9
def factor9 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (340501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((340501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (28197/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((28197/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (78687/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((78687/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,8,7,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation8.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation8.rel.index facts true).getD [] = (CoordinateRelation8.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation8.rel.terms) hs (by decide +kernel) hr
    unfold factor8
    norm_num [CoordinateRelation8.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation9.terms (by simpa [CoordinateRelation9.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation9.terms) hs (by decide +kernel) hr
    unfold factor9
    norm_num [CoordinateRelation9.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((429631/1000000),(826969/1000000)), ((43301/200000),(561747/1000000)), ((70447/500000),(110777/200000)), ((435551/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(267997/500000)), ((31/251),(528279/1000000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((536009/1000000),(220/251)), ((21441/40000),(220/251)), ((21441/40000),(220/251)), ((21441/40000),(220/251)), ((429631/1000000),(82739/100000)), ((43301/200000),(561747/1000000)), ((140863/1000000),(110777/200000)), ((1361/3125),(156699/200000)), ((79179/100000),1), ((31/251),(267997/500000)), ((31/251),(528279/1000000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(21441/40000)⟩, ⟨1,11,false,(267997/500000)⟩, ⟨2,6,false,(82739/100000)⟩, ⟨3,7,false,(561747/1000000)⟩, ⟨4,8,true,(140863/1000000)⟩, ⟨5,5,true,(21441/40000)⟩, ⟨6,4,true,(21441/40000)⟩, ⟨7,6,true,(429631/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(470329/1000000)), ((31/251),(31657/55000)), ((21441/40000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((429631/1000000),(826969/1000000)), ((43301/200000),(561747/1000000)), ((70441/500000),(110777/200000)), ((435551/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(267997/500000)), ((31/251),(528279/1000000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,9,true,(435539/1000000)⟩, ⟨9,2,true,(21441/40000)⟩, ⟨0,3,true,(107207/200000)⟩, ⟨2,6,false,(826969/1000000)⟩, ⟨4,8,true,(70441/500000)⟩, ⟨5,5,true,(107207/200000)⟩, ⟨6,4,true,(107207/200000)⟩, ⟨8,9,true,(435551/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨9,2,true,(107207/200000)⟩, ⟨4,8,true,(70447/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state50, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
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
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmpmmppm
