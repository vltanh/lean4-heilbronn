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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmppm

/-! The scalar contradiction of the CR/SH route Rppmpmmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppmp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (7,2,1) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((5122232431651/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4490870032813/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-8364570578871/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2845954341/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7139913/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((9135260993/2761000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2368467389/39218750000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((357/20000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-656782192807/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((458472694969/5020000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-398857252201/10040000000000))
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

def seeds : List Endpoint := [⟨149, false, (92793/200000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (17195459849129/25100000000000)⟩, ⟨368, false, (317662852431/1000000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (17537877/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (28637710529/63001000000)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨128, false, (26285284657/31500500000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (50651433/125500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (7035799250871/25100000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmppm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (92793/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((92793/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (17195459849129/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((17195459849129/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,6,8) false (317662852431/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((317662852431/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (34629896895003/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((34629896895003/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (17537877/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((17537877/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (28637710529/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((28637710529/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1210496874483/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1210496874483/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (26285284657/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((26285284657/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6579854846901/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (50651433/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((50651433/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (7035799250871/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-7035799250871/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (107207/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-107207/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2198177667/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2198177667/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,8,9⟩
def clause : Clause := [[(-1,[23, 289]), (1,[28, 239]), (-1,[29, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 3 7 8
def clause : Clause := [[(1,[37, 289]), (-1,[378, 29]), (-1,[78, 239]), (-1,[38, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(-1,[124, 369]), (-1,[146, 239]), (1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 7 0 4 8 9
def clause : Clause := [[(-1,[48, 579]), (-1,[489, 57]), (-1,[89, 457]), (1,[49, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 2 4 8 9
def clause : Clause := [[(-1,[248, 679]), (-1,[489, 267]), (1,[289, 467]), (-1,[249, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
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
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (1,[689, 247]), (-1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 70, 48], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [17, 71, 66], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [98, 88, 95, 92, 31], ⟨13, true, (27463/250000)⟩⟩, ⟨.polynomial 3, [99, 74, 96, 79, 33], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 4, [100, 67, 95, 78, 23], ⟨28, true, (12273/125000)⟩⟩, ⟨.polynomial 5, [100, 71, 98, 73, 22], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [77, 71, 76, 72, 22], ⟨126, true, (230777/1000000)⟩⟩, ⟨.polynomial 6, [23, 6, 77, 73, 78], ⟨269, false, (124939/200000)⟩⟩]
def state0 : List Endpoint := [⟨269, false, (124939/200000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨28, true, (12273/125000)⟩, ⟨123, true, (106073/1000000)⟩, ⟨13, true, (27463/250000)⟩, ⟨469, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [78, 71, 77, 73, 24], ⟨268, true, (103239/1000000)⟩⟩, ⟨.polynomial 8, [5, 70, 83, 71, 14], ⟨234, true, (21567/200000)⟩⟩, ⟨.polynomial 9, [0, 58, 80, 72, 27], ⟨346, true, (107961/1000000)⟩⟩, ⟨.polynomial 10, [1, 57, 82, 72, 19], ⟨248, true, (107961/1000000)⟩⟩, ⟨.polynomial 11, [0, 61, 80, 62, 30], ⟨489, true, (56901/500000)⟩⟩, ⟨.polynomial 12, [83, 58, 81, 61, 30], ⟨469, true, (230777/1000000)⟩⟩, ⟨.polynomial 13, [76, 49, 74, 61, 15], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 14, [103, 80, 95, 85, 13], ⟨26, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨489, true, (56901/500000)⟩, ⟨248, true, (107961/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨268, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [86, 60, 83, 64, 15], ⟨456, true, (102863/1000000)⟩⟩, ⟨.polynomial 16, [12, 70, 94, 91, 26], ⟨38, true, (104889/1000000)⟩⟩, ⟨.polynomial 17, [99, 51, 95, 55, 41], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 18, [93, 6, 82, 80, 21], ⟨248, true, (109659/1000000)⟩⟩, ⟨.polynomial 19, [104, 7, 97, 69, 46], ⟨589, true, (116641/1000000)⟩⟩, ⟨.polynomial 20, [85, 2, 84, 52, 13], ⟨789, true, (15151/125000)⟩⟩, ⟨.polynomial 21, [76, 116, 86, 112, 95, 107, 46], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 22, [93, 105, 9, 116, 88, 112, 39], ⟨16, true, (123163/1000000)⟩⟩]
def state2 : List Endpoint := [⟨16, true, (123163/1000000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (15151/125000)⟩, ⟨589, true, (116641/1000000)⟩, ⟨248, true, (109659/1000000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨38, true, (104889/1000000)⟩, ⟨456, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [96, 102, 73, 116, 92, 109, 37], ⟨47, true, (131659/1000000)⟩⟩, ⟨.polynomial 24, [61, 15, 81, 96, 84, 95, 41], ⟨136, true, (27513/200000)⟩⟩, ⟨.polynomial 25, [70, 6, 63, 98, 68, 96, 43], ⟨568, true, (94251/1000000)⟩⟩, ⟨.polynomial 26, [64, 95, 60, 97, 63, 7, 44], ⟨689, true, (27629/200000)⟩⟩, ⟨.polynomial 27, [83, 22, 107, 101, 10, 92, 37], ⟨37, true, (132801/1000000)⟩⟩, ⟨.polynomial 28, [24, 85, 106, 104, 23, 86, 38], ⟨36, true, (2969/31250)⟩⟩, ⟨.polynomial 29, [101, 86, 78, 103, 100, 89, 29], ⟨349, true, (16683/50000)⟩⟩, ⟨.polynomial 30, [79, 85, 69, 0, 78, 87, 35], ⟨467, true, (23783/250000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (23783/250000)⟩, ⟨349, true, (16683/50000)⟩, ⟨36, true, (2969/31250)⟩, ⟨37, true, (132801/1000000)⟩, ⟨689, true, (27629/200000)⟩, ⟨568, true, (94251/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨47, true, (131659/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [79, 85, 67, 1, 78, 86, 36], ⟨478, true, (7513/62500)⟩⟩, ⟨.polynomial 32, [123, 80, 118, 95, 4, 85, 60], ⟨357, true, (173701/1000000)⟩⟩, ⟨.polynomial 33, [129, 77, 105, 119, 127, 85, 61], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 34, [122, 74, 22, 120, 112, 86, 61], ⟨578, true, (122431/1000000)⟩⟩, ⟨.polynomial 35, [106, 70, 101, 83, 104, 74, 34], ⟨127, true, (196509/1000000)⟩⟩, ⟨.polynomial 36, [127, 75, 123, 95, 34, 77, 43], ⟨67, true, (49067/500000)⟩⟩, ⟨.polynomial 37, [28, 76, 109, 96, 34, 6, 46], ⟨267, true, (96591/1000000)⟩⟩, ⟨.polynomial 38, [19, 70, 26, 0, 107, 71, 48], ⟨467, true, (97813/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (97813/1000000)⟩, ⟨267, true, (96591/1000000)⟩, ⟨67, true, (49067/500000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨578, true, (122431/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨357, true, (173701/1000000)⟩, ⟨478, true, (7513/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (97813/1000000)⟩, ⟨267, true, (96591/1000000)⟩, ⟨67, true, (49067/500000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨578, true, (122431/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨357, true, (173701/1000000)⟩, ⟨478, true, (7513/62500)⟩, ⟨36, true, (2969/31250)⟩, ⟨689, true, (27629/200000)⟩, ⟨568, true, (94251/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨16, true, (123163/1000000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (15151/125000)⟩, ⟨589, true, (116641/1000000)⟩, ⟨248, true, (109659/1000000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨346, true, (107961/1000000)⟩, ⟨234, true, (21567/200000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨126, false, (100899/200000)⟩, ⟨149, false, (92793/200000)⟩, ⟨389, false, (17195459849129/25100000000000)⟩, ⟨368, false, (317662852431/1000000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (17537877/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (28637710529/63001000000)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨128, false, (26285284657/31500500000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (50651433/125500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 30, 31, 33, 34, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 68, 71, 72, 74, 75, 76, 77, 78, 79, 81, 83, 87, 88, 89, 90, 91, 92, 94, 95, 96, 98, 101, 102, 103, 104, 107, 108, 110, 111, 114, 117, 118, 121, 122, 123, 124, 125, 126, 127, 128, 130, 133, 136] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [80, 53, 64, 76, 79, 55, 27], ⟨479, true, (196509/1000000)⟩⟩, ⟨.polynomial 40, [20, 92, 80], ⟨24, true, (288863/1000000)⟩⟩, ⟨.polynomial 41, [14, 88, 65], ⟨14, true, (317659/1000000)⟩⟩, ⟨.polynomial 42, [15, 86, 2], ⟨49, true, (26323/62500)⟩⟩, ⟨.polynomial 43, [17, 88, 62], ⟨18, true, (309163/1000000)⟩⟩, ⟨.polynomial 44, [7, 89, 59], ⟨78, true, (142067/500000)⟩⟩, ⟨.polynomial 45, [8, 89, 59], ⟨69, true, (142067/500000)⟩⟩, ⟨.polynomial 46, [21, 83, 76], ⟨239, true, (32543/100000)⟩⟩]
def state5 : List Endpoint := [⟨239, true, (32543/100000)⟩, ⟨69, true, (142067/500000)⟩, ⟨78, true, (142067/500000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨49, true, (26323/62500)⟩, ⟨14, true, (317659/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨479, true, (196509/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [87, 85, 26], ⟨245, true, (288863/1000000)⟩⟩, ⟨.polynomial 48, [52, 88, 34], ⟨146, false, (276359/500000)⟩⟩, ⟨.polynomial 49, [53, 13, 73], ⟨247, false, (293493/500000)⟩⟩, ⟨.polynomial 50, [90, 53, 32], ⟨269, false, (276359/500000)⟩⟩, ⟨.polynomial 51, [17, 88, 72], ⟨259, true, (317659/1000000)⟩⟩, ⟨.polynomial 52, [14, 37, 67], ⟨278, true, (29283/100000)⟩⟩, ⟨.polynomial 53, [15, 90, 67], ⟨269, true, (282591/1000000)⟩⟩, ⟨.polynomial 54, [37, 87, 15], ⟨347, true, (149387/500000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (149387/500000)⟩, ⟨269, true, (282591/1000000)⟩, ⟨278, true, (29283/100000)⟩, ⟨259, true, (317659/1000000)⟩, ⟨269, false, (276359/500000)⟩, ⟨247, false, (293493/500000)⟩, ⟨146, false, (276359/500000)⟩, ⟨245, true, (288863/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [79, 16, 75], ⟨146, true, (283813/1000000)⟩⟩, ⟨.polynomial 56, [80, 24, 73], ⟨148, true, (9569/31250)⟩⟩, ⟨.polynomial 57, [80, 22, 74], ⟨158, true, (308431/1000000)⟩⟩, ⟨.polynomial 58, [76, 7], ⟨129, true, (64129/500000)⟩⟩, ⟨.polynomial 59, [77, 10], ⟨149, true, (64129/500000)⟩⟩, ⟨.polynomial 60, [110], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 61, [96], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [75, 45, 114, 31, 111, 29, 90], ⟨567, true, (51041/500000)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (51041/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨158, true, (308431/1000000)⟩, ⟨148, true, (9569/31250)⟩, ⟨146, true, (283813/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [75, 87, 110, 36, 111, 89, 85], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [74, 87, 111, 113, 23, 16, 105], ⟨247, true, (345951/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [75, 88, 112, 114, 117, 44, 9], ⟨467, true, (121277/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 89, 113, 115, 117, 93, 9], ⟨478, true, (37313/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [76, 3, 111, 116, 47, 105, 13], ⟨267, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 38, 22, 113, 123, 110, 21], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [77, 45, 113, 24, 124, 111, 22], ⟨237, true, (168347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [74, 14, 56, 110, 74], ⟨126, false, (249841/500000)⟩⟩]
def state8 : List Endpoint := [⟨126, false, (249841/500000)⟩, ⟨237, true, (168347/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨267, true, (15181/125000)⟩, ⟨478, true, (37313/250000)⟩, ⟨467, true, (121277/1000000)⟩, ⟨247, true, (345951/1000000)⟩, ⟨579, true, (28993/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [75, 15, 57, 111, 74, 12], ⟨269, false, (486073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [76, 16, 58, 112, 56, 107], ⟨346, true, (54277/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [77, 17, 59, 113, 112, 13], ⟨469, true, (238329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, true⟩, [78, 98, 38, 9, 81, 70], ⟨347, false, (657013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [79, 99, 39, 10, 23, 101, 97], ⟨579, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [26, 10, 8, 116, 118, 110, 107], ⟨368, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [80, 3, 23, 117, 118, 18], ⟨126, true, (237361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [81, 4, 24, 118, 56, 114], ⟨268, true, (108991/1000000)⟩⟩]
def state9 : List Endpoint := [⟨268, true, (108991/1000000)⟩, ⟨126, true, (237361/1000000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (116837/1000000)⟩, ⟨347, false, (657013/1000000)⟩, ⟨469, true, (238329/1000000)⟩, ⟨346, true, (54277/500000)⟩, ⟨269, false, (486073/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨268, true, (108991/1000000)⟩, ⟨126, true, (237361/1000000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (116837/1000000)⟩, ⟨347, false, (657013/1000000)⟩, ⟨469, true, (238329/1000000)⟩, ⟨346, true, (54277/500000)⟩, ⟨269, false, (486073/1000000)⟩, ⟨126, false, (249841/500000)⟩, ⟨237, true, (168347/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨267, true, (15181/125000)⟩, ⟨478, true, (37313/250000)⟩, ⟨467, true, (121277/1000000)⟩, ⟨247, true, (345951/1000000)⟩, ⟨567, true, (51041/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨158, true, (308431/1000000)⟩, ⟨347, true, (149387/500000)⟩, ⟨269, true, (282591/1000000)⟩, ⟨278, true, (29283/100000)⟩, ⟨247, false, (293493/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨49, true, (26323/62500)⟩, ⟨14, true, (317659/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨479, true, (196509/1000000)⟩, ⟨36, true, (2969/31250)⟩, ⟨689, true, (27629/200000)⟩, ⟨568, true, (94251/1000000)⟩, ⟨136, true, (27513/200000)⟩, ⟨589, true, (116641/1000000)⟩, ⟨248, true, (109659/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨389, false, (17195459849129/25100000000000)⟩, ⟨368, false, (317662852431/1000000000000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (17537877/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (28637710529/63001000000)⟩, ⟨129, false, (1210496874483/2200000000000)⟩, ⟨128, false, (26285284657/31500500000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (50651433/125500000)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 26, 29, 31, 35, 36, 37, 38, 39, 48, 49, 50, 51, 56, 57, 60, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 128, 130, 131, 132, 133, 134] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [53, 5, 22, 85, 54, 18], ⟨146, false, (97459/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [54, 6, 23, 86, 54], ⟨469, false, (62613/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [55, 7, 24, 87, 54, 18, 72], ⟨156, false, (113691/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [56, 8, 25, 88, 52, 42], ⟨169, false, (464033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 34, 86, 18, 99, 32, 94], ⟨17, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [55, 73, 5, 6, 30, 80, 79], ⟨456, true, (118813/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [13, 69, 88, 17, 54, 53], ⟨278, false, (628067/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,8, true⟩, [14, 70, 89, 18, 63, 48, 47], ⟨378, false, (280463/500000)⟩⟩]
def state10 : List Endpoint := [⟨378, false, (280463/500000)⟩, ⟨278, false, (628067/1000000)⟩, ⟨456, true, (118813/1000000)⟩, ⟨17, true, (116837/1000000)⟩, ⟨169, false, (464033/1000000)⟩, ⟨156, false, (113691/200000)⟩, ⟨469, false, (62613/125000)⟩, ⟨146, false, (97459/200000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 71, 90, 19, 33, 2, 81], ⟨457, true, (135413/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [16, 72, 91, 20, 90, 41], ⟨789, true, (159213/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [3, 74, 10, 21, 35, 1, 84], ⟨456, true, (64681/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [58, 1, 93, 34, 58], ⟨278, false, (312141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [58, 84, 49, 33, 108, 41, 107], ⟨27, true, (59927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [17, 26, 91, 19, 109, 42, 0], ⟨26, true, (125161/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [6, 78, 16, 92, 31, 9, 40], ⟨16, true, (17561/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,8, true⟩, [7, 79, 17, 93, 102, 3], ⟨268, false, (80371/200000)⟩⟩]
def state11 : List Endpoint := [⟨268, false, (80371/200000)⟩, ⟨16, true, (17561/100000)⟩, ⟨26, true, (125161/1000000)⟩, ⟨27, true, (59927/500000)⟩, ⟨278, false, (312141/500000)⟩, ⟨456, true, (64681/500000)⟩, ⟨789, true, (159213/1000000)⟩, ⟨457, true, (135413/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [8, 80, 18, 94, 20, 95], ⟨346, false, (105933/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [16, 86, 30, 89, 46, 112, 3], ⟨27, true, (68259/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [17, 87, 31, 90, 64, 1], ⟨347, false, (622807/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [18, 88, 32, 91, 99, 53], ⟨137, true, (158703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, true⟩, [19, 89, 33, 92, 65, 63, 61], ⟨378, false, (553929/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [18, 90, 36, 92, 115, 38, 52], ⟨37, true, (200201/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [18, 85, 87, 91, 61, 20], ⟨479, false, (49139/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [19, 86, 88, 92, 43, 56, 58], ⟨578, true, (141663/1000000)⟩⟩]
def state12 : List Endpoint := [⟨578, true, (141663/1000000)⟩, ⟨479, false, (49139/125000)⟩, ⟨37, true, (200201/1000000)⟩, ⟨378, false, (553929/1000000)⟩, ⟨137, true, (158703/1000000)⟩, ⟨347, false, (622807/1000000)⟩, ⟨27, true, (68259/500000)⟩, ⟨346, false, (105933/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨578, true, (141663/1000000)⟩, ⟨479, false, (49139/125000)⟩, ⟨37, true, (200201/1000000)⟩, ⟨378, false, (553929/1000000)⟩, ⟨137, true, (158703/1000000)⟩, ⟨347, false, (622807/1000000)⟩, ⟨27, true, (68259/500000)⟩, ⟨268, false, (80371/200000)⟩, ⟨16, true, (17561/100000)⟩, ⟨26, true, (125161/1000000)⟩, ⟨456, true, (64681/500000)⟩, ⟨789, true, (159213/1000000)⟩, ⟨457, true, (135413/1000000)⟩, ⟨17, true, (116837/1000000)⟩, ⟨469, false, (62613/125000)⟩, ⟨146, false, (97459/200000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (116837/1000000)⟩, ⟨469, true, (238329/1000000)⟩, ⟨346, true, (54277/500000)⟩, ⟨269, false, (486073/1000000)⟩, ⟨126, false, (249841/500000)⟩, ⟨237, true, (168347/1000000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨267, true, (15181/125000)⟩, ⟨478, true, (37313/250000)⟩, ⟨467, true, (121277/1000000)⟩, ⟨567, true, (51041/500000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨129, true, (64129/500000)⟩, ⟨247, false, (293493/500000)⟩, ⟨49, true, (26323/62500)⟩, ⟨479, true, (196509/1000000)⟩, ⟨689, true, (27629/200000)⟩, ⟨248, true, (109659/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 19, 22, 23, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 48, 51, 54, 56, 60, 62, 63, 66, 68, 70, 71, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [9, 82, 74], ⟨24, true, (311161/1000000)⟩⟩, ⟨.polynomial 63, [81, 14, 62], ⟨15, true, (302837/1000000)⟩⟩, ⟨.polynomial 64, [10, 80, 60], ⟨18, true, (36161/100000)⟩⟩, ⟨.polynomial 65, [25, 74, 68], ⟨239, true, (354347/1000000)⟩⟩, ⟨.polynomial 66, [78, 76, 14], ⟨245, true, (157681/500000)⟩⟩, ⟨.polynomial 67, [29, 76, 58], ⟨269, true, (38431/125000)⟩⟩, ⟨.polynomial 68, [25, 72, 24], ⟨349, true, (439883/1000000)⟩⟩, ⟨.polynomial 69, [74, 23, 61], ⟨378, true, (308469/1000000)⟩⟩]
def state13 : List Endpoint := [⟨378, true, (308469/1000000)⟩, ⟨349, true, (439883/1000000)⟩, ⟨269, true, (38431/125000)⟩, ⟨245, true, (157681/500000)⟩, ⟨239, true, (354347/1000000)⟩, ⟨18, true, (36161/100000)⟩, ⟨15, true, (302837/1000000)⟩, ⟨24, true, (311161/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [24, 74, 42], ⟨389, true, (176807/500000)⟩⟩, ⟨.polynomial 71, [71, 35, 68], ⟨146, true, (307277/1000000)⟩⟩, ⟨.polynomial 72, [72, 35, 66], ⟨148, true, (83813/250000)⟩⟩, ⟨.polynomial 73, [72, 38, 70], ⟨156, true, (144041/500000)⟩⟩, ⟨.polynomial 74, [73, 12, 68], ⟨158, true, (327663/1000000)⟩⟩, ⟨.polynomial 4, [98, 83, 49, 89, 59], ⟨28, true, (19693/200000)⟩⟩, ⟨.polynomial 5, [13, 44, 98, 87, 59], ⟨29, true, (1862/15625)⟩⟩, ⟨.polynomial 75, [91, 88, 11, 50, 56], ⟨234, true, (117969/1000000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (117969/1000000)⟩, ⟨29, true, (1862/15625)⟩, ⟨28, true, (19693/200000)⟩, ⟨158, true, (327663/1000000)⟩, ⟨156, true, (144041/500000)⟩, ⟨148, true, (83813/250000)⟩, ⟨146, true, (307277/1000000)⟩, ⟨389, true, (176807/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [90, 86, 51, 10, 60], ⟨268, true, (112101/1000000)⟩⟩, ⟨.polynomial 76, [16, 80, 49, 12, 61], ⟨45, true, (184551/1000000)⟩⟩, ⟨.polynomial 9, [2, 8, 92, 87, 63], ⟨346, true, (114993/1000000)⟩⟩, ⟨.polynomial 10, [3, 8, 94, 87, 59], ⟨248, true, (59379/500000)⟩⟩, ⟨.polynomial 77, [5, 31, 97, 91, 61], ⟨79, true, (95283/1000000)⟩⟩, ⟨.polynomial 78, [80, 5, 88, 96, 25, 95, 52], ⟨136, true, (153789/1000000)⟩⟩, ⟨.polynomial 25, [10, 2, 80, 17, 9, 96, 67], ⟨568, true, (5363/50000)⟩⟩, ⟨.polynomial 79, [77, 96, 34, 97, 76, 3, 54], ⟨689, true, (30799/200000)⟩⟩]
def state15 : List Endpoint := [⟨689, true, (30799/200000)⟩, ⟨568, true, (5363/50000)⟩, ⟨136, true, (153789/1000000)⟩, ⟨79, true, (95283/1000000)⟩, ⟨248, true, (59379/500000)⟩, ⟨346, true, (114993/1000000)⟩, ⟨45, true, (184551/1000000)⟩, ⟨268, true, (112101/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [6, 28, 36, 53, 104, 93, 63], ⟨47, true, (37539/250000)⟩⟩, ⟨.polynomial 28, [11, 91, 102, 48, 10, 41, 66], ⟨36, true, (120261/1000000)⟩⟩, ⟨.polynomial 31, [88, 17, 82, 19, 15, 91, 64], ⟨478, true, (152171/1000000)⟩⟩, ⟨.polynomial 81, [110, 60, 107, 20, 29, 90, 77], ⟨357, true, (99851/500000)⟩⟩, ⟨.polynomial 82, [27, 45, 101, 108, 13, 40, 78], ⟨257, true, (28353/200000)⟩⟩, ⟨.polynomial 35, [103, 84, 23, 91, 102, 88, 43], ⟨127, true, (203199/1000000)⟩⟩, ⟨.polynomial 36, [113, 89, 28, 97, 59, 57, 69], ⟨67, true, (60751/500000)⟩⟩, ⟨.polynomial 39, [106, 84, 21, 102, 105, 86, 32], ⟨126, true, (258877/1000000)⟩⟩]
def state16 : List Endpoint := [⟨126, true, (258877/1000000)⟩, ⟨67, true, (60751/500000)⟩, ⟨127, true, (203199/1000000)⟩, ⟨257, true, (28353/200000)⟩, ⟨357, true, (99851/500000)⟩, ⟨478, true, (152171/1000000)⟩, ⟨36, true, (120261/1000000)⟩, ⟨47, true, (37539/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [107, 85, 22, 103, 106, 87, 53], ⟨479, true, (40733/200000)⟩⟩, ⟨.polynomial 41, [8, 46, 95], ⟨14, true, (359993/1000000)⟩⟩, ⟨.polynomial 83, [114, 13, 51], ⟨59, true, (1907/6250)⟩⟩, ⟨.polynomial 44, [4, 113, 89], ⟨78, true, (153751/500000)⟩⟩, ⟨.polynomial 48, [81, 110, 26], ⟨126, false, (238109/500000)⟩⟩, ⟨.polynomial 50, [111, 81, 31], ⟨469, false, (476047/1000000)⟩⟩, ⟨.polynomial 84, [82, 109, 5], ⟨247, false, (57983/100000)⟩⟩, ⟨.polynomial 51, [10, 110, 56], ⟨259, true, (175801/500000)⟩⟩]
def state17 : List Endpoint := [⟨259, true, (175801/500000)⟩, ⟨247, false, (57983/100000)⟩, ⟨469, false, (476047/1000000)⟩, ⟨126, false, (238109/500000)⟩, ⟨78, true, (153751/500000)⟩, ⟨59, true, (1907/6250)⟩, ⟨14, true, (359993/1000000)⟩, ⟨479, true, (40733/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨259, true, (175801/500000)⟩, ⟨247, false, (57983/100000)⟩, ⟨469, false, (476047/1000000)⟩, ⟨126, false, (238109/500000)⟩, ⟨78, true, (153751/500000)⟩, ⟨59, true, (1907/6250)⟩, ⟨14, true, (359993/1000000)⟩, ⟨479, true, (40733/200000)⟩, ⟨126, true, (258877/1000000)⟩, ⟨127, true, (203199/1000000)⟩, ⟨257, true, (28353/200000)⟩, ⟨357, true, (99851/500000)⟩, ⟨478, true, (152171/1000000)⟩, ⟨36, true, (120261/1000000)⟩, ⟨47, true, (37539/250000)⟩, ⟨689, true, (30799/200000)⟩, ⟨568, true, (5363/50000)⟩, ⟨136, true, (153789/1000000)⟩, ⟨79, true, (95283/1000000)⟩, ⟨248, true, (59379/500000)⟩, ⟨346, true, (114993/1000000)⟩, ⟨268, true, (112101/1000000)⟩, ⟨29, true, (1862/15625)⟩, ⟨146, true, (307277/1000000)⟩, ⟨378, true, (308469/1000000)⟩, ⟨269, true, (38431/125000)⟩, ⟨245, true, (157681/500000)⟩, ⟨239, true, (354347/1000000)⟩, ⟨18, true, (36161/100000)⟩, ⟨15, true, (302837/1000000)⟩, ⟨24, true, (311161/1000000)⟩, ⟨378, false, (553929/1000000)⟩, ⟨347, false, (622807/1000000)⟩, ⟨27, true, (68259/500000)⟩, ⟨268, false, (80371/200000)⟩, ⟨26, true, (125161/1000000)⟩, ⟨456, true, (64681/500000)⟩, ⟨789, true, (159213/1000000)⟩, ⟨457, true, (135413/1000000)⟩, ⟨17, true, (116837/1000000)⟩, ⟨146, false, (97459/200000)⟩, ⟨269, false, (486073/1000000)⟩, ⟨267, true, (15181/125000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 30, 32, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 49, 50, 51, 52, 53, 55, 60, 64, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [42, 21, 60], ⟨278, true, (326549/1000000)⟩⟩, ⟨.polynomial 56, [68, 13, 62], ⟨148, true, (338171/1000000)⟩⟩, ⟨.polynomial 58, [64, 43], ⟨129, true, (73217/500000)⟩⟩, ⟨.polynomial 59, [65, 43], ⟨149, true, (146101/1000000)⟩⟩, ⟨.polynomial 60, [33], ⟨13, true, (302837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [63, 25, 92, 18, 90, 16, 43], ⟨567, true, (111181/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [63, 73, 45, 20, 11, 74, 71], ⟨579, true, (59599/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 73, 46, 92, 37, 33, 87], ⟨247, true, (365851/1000000)⟩⟩]
def state18 : List Endpoint := [⟨247, true, (365851/1000000)⟩, ⟨579, true, (59599/500000)⟩, ⟨567, true, (111181/1000000)⟩, ⟨13, true, (302837/1000000)⟩, ⟨149, true, (146101/1000000)⟩, ⟨129, true, (73217/500000)⟩, ⟨148, true, (338171/1000000)⟩, ⟨278, true, (326549/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [63, 74, 47, 93, 95, 44, 31], ⟨467, true, (129631/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [64, 75, 48, 94, 95, 78, 7], ⟨478, true, (38439/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [64, 3, 28, 95, 45, 87, 35], ⟨267, true, (64513/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [64, 48, 29, 15, 101, 92, 38], ⟨237, true, (11543/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [64, 35, 20, 91, 63, 9], ⟨269, false, (11517/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [65, 36, 21, 92, 91, 9], ⟨469, true, (258801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 81, 23, 6, 14, 82, 79], ⟨579, true, (60219/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [16, 6, 4, 94, 96, 88, 39], ⟨368, true, (127559/1000000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (127559/1000000)⟩, ⟨579, true, (60219/500000)⟩, ⟨469, true, (258801/1000000)⟩, ⟨269, false, (11517/25000)⟩, ⟨237, true, (11543/62500)⟩, ⟨267, true, (64513/500000)⟩, ⟨478, true, (38439/250000)⟩, ⟨467, true, (129631/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [67, 2, 41, 95, 35, 91], ⟨268, true, (115293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [68, 3, 42, 96, 69, 13], ⟨146, false, (92109/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [69, 4, 43, 97, 68, 61, 83], ⟨156, false, (55333/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [68, 35, 2, 96, 52, 104, 23], ⟨67, true, (61409/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [7, 79, 96, 9, 54, 68], ⟨278, false, (301867/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 80, 97, 10, 47, 57, 89], ⟨457, true, (14523/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [9, 81, 98, 11, 101, 24], ⟨467, false, (265069/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 82, 99, 12, 98, 38], ⟨789, true, (171189/1000000)⟩⟩]
def state20 : List Endpoint := [⟨789, true, (171189/1000000)⟩, ⟨467, false, (265069/1000000)⟩, ⟨457, true, (14523/100000)⟩, ⟨278, false, (301867/500000)⟩, ⟨67, true, (61409/500000)⟩, ⟨156, false, (55333/100000)⟩, ⟨146, false, (92109/200000)⟩, ⟨268, true, (115293/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 84, 7, 13, 3], ⟨268, false, (95427/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 85, 8, 14, 51, 3, 94], ⟨456, true, (137227/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [74, 2, 102, 25, 115, 54, 110], ⟨17, true, (243/2000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [75, 3, 103, 26, 49, 109], ⟨79, true, (96911/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [60, 19, 100, 48, 118, 58, 61], ⟨26, true, (133611/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [61, 20, 101, 49, 24, 35, 2], ⟨16, true, (24357/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [61, 90, 14, 102, 62, 103], ⟨346, false, (199033/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [13, 95, 22, 98, 61, 120, 2], ⟨27, true, (29051/200000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (29051/200000)⟩, ⟨346, false, (199033/500000)⟩, ⟨16, true, (24357/125000)⟩, ⟨26, true, (133611/1000000)⟩, ⟨79, true, (96911/1000000)⟩, ⟨17, true, (243/2000)⟩, ⟨456, true, (137227/1000000)⟩, ⟨268, false, (95427/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨27, true, (29051/200000)⟩, ⟨346, false, (199033/500000)⟩, ⟨16, true, (24357/125000)⟩, ⟨26, true, (133611/1000000)⟩, ⟨79, true, (96911/1000000)⟩, ⟨17, true, (243/2000)⟩, ⟨456, true, (137227/1000000)⟩, ⟨268, false, (95427/250000)⟩, ⟨789, true, (171189/1000000)⟩, ⟨467, false, (265069/1000000)⟩, ⟨457, true, (14523/100000)⟩, ⟨67, true, (61409/500000)⟩, ⟨156, false, (55333/100000)⟩, ⟨146, false, (92109/200000)⟩, ⟨368, true, (127559/1000000)⟩, ⟨579, true, (60219/500000)⟩, ⟨469, true, (258801/1000000)⟩, ⟨269, false, (11517/25000)⟩, ⟨237, true, (11543/62500)⟩, ⟨267, true, (64513/500000)⟩, ⟨478, true, (38439/250000)⟩, ⟨467, true, (129631/1000000)⟩, ⟨567, true, (111181/1000000)⟩, ⟨13, true, (302837/1000000)⟩, ⟨149, true, (146101/1000000)⟩, ⟨129, true, (73217/500000)⟩, ⟨247, false, (57983/100000)⟩, ⟨469, false, (476047/1000000)⟩, ⟨126, false, (238109/500000)⟩, ⟨479, true, (40733/200000)⟩, ⟨127, true, (203199/1000000)⟩, ⟨257, true, (28353/200000)⟩, ⟨36, true, (120261/1000000)⟩, ⟨47, true, (37539/250000)⟩, ⟨689, true, (30799/200000)⟩, ⟨136, true, (153789/1000000)⟩, ⟨248, true, (59379/500000)⟩, ⟨346, true, (114993/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 49, 51, 52, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [13, 56, 21, 59, 42, 1], ⟨347, false, (602889/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [14, 57, 22, 60, 67, 36], ⟨137, true, (171197/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [15, 58, 23, 61, 41, 29], ⟨479, false, (94129/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [15, 59, 25, 61, 82, 26, 35], ⟨37, true, (113413/500000)⟩⟩, ⟨.polynomial 62, [7, 82, 75], ⟨24, true, (319611/1000000)⟩⟩, ⟨.polynomial 85, [38, 9, 34], ⟨49, true, (112683/250000)⟩⟩, ⟨.polynomial 63, [83, 11, 64], ⟨15, true, (123/400)⟩⟩, ⟨.polynomial 64, [9, 82, 62], ⟨18, true, (47607/125000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (47607/125000)⟩, ⟨15, true, (123/400)⟩, ⟨49, true, (112683/250000)⟩, ⟨24, true, (319611/1000000)⟩, ⟨37, true, (113413/500000)⟩, ⟨479, false, (94129/250000)⟩, ⟨137, true, (171197/1000000)⟩, ⟨347, false, (602889/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [19, 12, 60], ⟨69, true, (312729/1000000)⟩⟩, ⟨.polynomial 65, [27, 77, 71], ⟨239, true, (5792/15625)⟩⟩, ⟨.polynomial 66, [81, 79, 16], ⟨245, true, (323227/1000000)⟩⟩, ⟨.polynomial 87, [42, 79, 26], ⟨259, true, (355203/1000000)⟩⟩, ⟨.polynomial 67, [31, 80, 64], ⟨269, true, (157513/500000)⟩⟩, ⟨.polynomial 68, [50, 76, 29], ⟨349, true, (233397/500000)⟩⟩, ⟨.polynomial 69, [78, 28, 67], ⟨378, true, (313559/1000000)⟩⟩, ⟨.polynomial 70, [29, 78, 49], ⟨389, true, (187277/500000)⟩⟩]
def state23 : List Endpoint := [⟨389, true, (187277/500000)⟩, ⟨378, true, (313559/1000000)⟩, ⟨349, true, (233397/500000)⟩, ⟨269, true, (157513/500000)⟩, ⟨259, true, (355203/1000000)⟩, ⟨245, true, (323227/1000000)⟩, ⟨239, true, (5792/15625)⟩, ⟨69, true, (312729/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 71, [75, 37, 72], ⟨146, true, (315631/1000000)⟩⟩, ⟨.polynomial 72, [76, 37, 71], ⟨148, true, (84939/250000)⟩⟩, ⟨.polynomial 5, [13, 43, 98, 88, 64], ⟨29, true, (127033/1000000)⟩⟩, ⟨.polynomial 75, [92, 89, 9, 55, 62], ⟨234, true, (123861/1000000)⟩⟩, ⟨.polynomial 7, [91, 87, 56, 7, 65], ⟨268, true, (727/6250)⟩⟩, ⟨.polynomial 76, [16, 81, 15, 10, 66], ⟨45, true, (200129/1000000)⟩⟩, ⟨.polynomial 9, [2, 5, 93, 88, 68], ⟨346, true, (118239/1000000)⟩⟩, ⟨.polynomial 10, [3, 5, 95, 88, 65], ⟨248, true, (7603/62500)⟩⟩]
def state24 : List Endpoint := [⟨248, true, (7603/62500)⟩, ⟨346, true, (118239/1000000)⟩, ⟨45, true, (200129/1000000)⟩, ⟨268, true, (727/6250)⟩, ⟨234, true, (123861/1000000)⟩, ⟨29, true, (127033/1000000)⟩, ⟨148, true, (84939/250000)⟩, ⟨146, true, (315631/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [13, 48, 96, 84, 69], ⟨145, true, (63757/500000)⟩⟩, ⟨.polynomial 89, [84, 77, 54, 81, 34], ⟨179, true, (20817/200000)⟩⟩, ⟨.polynomial 77, [7, 34, 100, 94, 69], ⟨79, true, (98447/1000000)⟩⟩, ⟨.polynomial 90, [100, 18, 11, 30, 17, 102, 70], ⟨36, true, (129609/1000000)⟩⟩, ⟨.polynomial 78, [84, 8, 92, 100, 26, 99, 54], ⟨136, true, (39659/250000)⟩⟩, ⟨.polynomial 79, [82, 99, 37, 100, 81, 5, 55], ⟨689, true, (3957/25000)⟩⟩, ⟨.polynomial 80, [8, 28, 40, 53, 107, 96, 71], ⟨47, true, (20363/125000)⟩⟩, ⟨.polynomial 31, [90, 15, 85, 17, 13, 93, 71], ⟨478, true, (159229/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (159229/1000000)⟩, ⟨47, true, (20363/125000)⟩, ⟨689, true, (3957/25000)⟩, ⟨136, true, (39659/250000)⟩, ⟨36, true, (129609/1000000)⟩, ⟨79, true, (98447/1000000)⟩, ⟨179, true, (20817/200000)⟩, ⟨145, true, (63757/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 81, [111, 61, 109, 18, 28, 92, 82], ⟨357, true, (10519/50000)⟩⟩, ⟨.polynomial 82, [28, 48, 103, 110, 14, 43, 83], ⟨257, true, (36789/250000)⟩⟩, ⟨.polynomial 91, [23, 8, 94, 64, 22, 93, 79], ⟨157, true, (3051/31250)⟩⟩, ⟨.polynomial 35, [106, 9, 22, 94, 105, 91, 62], ⟨127, true, (13591/62500)⟩⟩, ⟨.polynomial 36, [115, 92, 29, 100, 59, 58, 77], ⟨67, true, (31979/250000)⟩⟩, ⟨.polynomial 39, [109, 89, 20, 105, 108, 11, 34], ⟨126, true, (275089/1000000)⟩⟩, ⟨.polynomial 39, [110, 90, 21, 106, 109, 12, 66], ⟨479, true, (27187/125000)⟩⟩, ⟨.polynomial 41, [8, 44, 98], ⟨14, true, (94351/250000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (94351/250000)⟩, ⟨479, true, (27187/125000)⟩, ⟨126, true, (275089/1000000)⟩, ⟨67, true, (31979/250000)⟩, ⟨127, true, (13591/62500)⟩, ⟨157, true, (3051/31250)⟩, ⟨257, true, (36789/250000)⟩, ⟨357, true, (10519/50000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨14, true, (94351/250000)⟩, ⟨479, true, (27187/125000)⟩, ⟨126, true, (275089/1000000)⟩, ⟨67, true, (31979/250000)⟩, ⟨127, true, (13591/62500)⟩, ⟨157, true, (3051/31250)⟩, ⟨257, true, (36789/250000)⟩, ⟨357, true, (10519/50000)⟩, ⟨478, true, (159229/1000000)⟩, ⟨47, true, (20363/125000)⟩, ⟨689, true, (3957/25000)⟩, ⟨136, true, (39659/250000)⟩, ⟨36, true, (129609/1000000)⟩, ⟨79, true, (98447/1000000)⟩, ⟨179, true, (20817/200000)⟩, ⟨145, true, (63757/500000)⟩, ⟨248, true, (7603/62500)⟩, ⟨346, true, (118239/1000000)⟩, ⟨268, true, (727/6250)⟩, ⟨29, true, (127033/1000000)⟩, ⟨146, true, (315631/1000000)⟩, ⟨378, true, (313559/1000000)⟩, ⟨269, true, (157513/500000)⟩, ⟨245, true, (323227/1000000)⟩, ⟨239, true, (5792/15625)⟩, ⟨18, true, (47607/125000)⟩, ⟨24, true, (319611/1000000)⟩, ⟨347, false, (602889/1000000)⟩, ⟨27, true, (29051/200000)⟩, ⟨26, true, (133611/1000000)⟩, ⟨17, true, (243/2000)⟩, ⟨456, true, (137227/1000000)⟩, ⟨268, false, (95427/250000)⟩, ⟨789, true, (171189/1000000)⟩, ⟨457, true, (14523/100000)⟩, ⟨146, false, (92109/200000)⟩, ⟨579, true, (60219/500000)⟩, ⟨269, false, (11517/25000)⟩, ⟨267, true, (64513/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 25, 27, 29, 30, 32, 35, 39, 40, 43, 45, 46, 47, 48, 50, 53, 55, 57, 59, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 92, [76, 30, 5], ⟨15, true, (78033/250000)⟩⟩, ⟨.polynomial 44, [4, 75, 54], ⟨78, true, (78479/250000)⟩⟩, ⟨.polynomial 45, [5, 15, 54], ⟨69, true, (319363/1000000)⟩⟩, ⟨.polynomial 48, [49, 73, 23], ⟨126, false, (58483/125000)⟩⟩, ⟨.polynomial 50, [74, 49, 26], ⟨469, false, (468469/1000000)⟩⟩, ⟨.polynomial 84, [50, 72, 6], ⟨247, false, (565999/1000000)⟩⟩, ⟨.polynomial 51, [12, 73, 42], ⟨259, true, (180297/500000)⟩⟩, ⟨.polynomial 52, [45, 25, 60], ⟨278, true, (169173/500000)⟩⟩]
def state27 : List Endpoint := [⟨278, true, (169173/500000)⟩, ⟨259, true, (180297/500000)⟩, ⟨247, false, (565999/1000000)⟩, ⟨469, false, (468469/1000000)⟩, ⟨126, false, (58483/125000)⟩, ⟨69, true, (319363/1000000)⟩, ⟨78, true, (78479/250000)⟩, ⟨15, true, (78033/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [66, 16, 62], ⟨148, true, (345229/1000000)⟩⟩, ⟨.polynomial 93, [65, 23, 61], ⟨169, true, (58017/200000)⟩⟩, ⟨.polynomial 58, [0, 47], ⟨129, true, (159453/1000000)⟩⟩, ⟨.polynomial 59, [1, 46], ⟨149, true, (159491/1000000)⟩⟩, ⟨.polynomial 60, [11], ⟨13, true, (78033/250000)⟩⟩, ⟨.polynomial 61, [28], ⟨134, false, (436243/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [65, 31, 91, 26, 90, 21, 48], ⟨567, true, (57201/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [64, 20, 45, 91, 41, 38, 86], ⟨247, true, (46629/125000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (46629/125000)⟩, ⟨567, true, (57201/500000)⟩, ⟨134, false, (436243/500000)⟩, ⟨13, true, (78033/250000)⟩, ⟨149, true, (159491/1000000)⟩, ⟨129, true, (159453/1000000)⟩, ⟨169, true, (58017/200000)⟩, ⟨148, true, (345229/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 21, 46, 92, 93, 47, 36], ⟨467, true, (132513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [65, 53, 30, 93, 46, 85, 39], ⟨267, true, (8231/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 28, 15, 92, 98, 90, 42], ⟨236, true, (122463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [66, 52, 32, 17, 99, 91, 43], ⟨237, true, (192453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [66, 40, 22, 90, 65, 9], ⟨269, false, (90189/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [67, 41, 23, 91, 90, 9], ⟨469, true, (66709/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [68, 80, 26, 6, 38, 13], ⟨478, true, (31967/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 81, 27, 7, 16, 82, 80], ⟨579, true, (7587/62500)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (7587/62500)⟩, ⟨478, true, (31967/200000)⟩, ⟨469, true, (66709/250000)⟩, ⟨269, false, (90189/200000)⟩, ⟨237, true, (192453/1000000)⟩, ⟨236, true, (122463/1000000)⟩, ⟨267, true, (8231/62500)⟩, ⟨467, true, (132513/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 7, 6, 94, 96, 88, 45], ⟨368, true, (3231/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [70, 3, 47, 95, 41, 91], ⟨268, true, (58679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [71, 4, 48, 96, 72, 14], ⟨146, false, (225773/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [72, 5, 49, 97, 71, 66, 84], ⟨156, false, (274359/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [7, 80, 95, 10, 60, 71], ⟨278, false, (593691/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 81, 96, 11, 52, 60, 88], ⟨457, true, (149601/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 82, 97, 12, 96, 40], ⟨789, true, (21971/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [2, 84, 5, 13, 2], ⟨268, false, (73799/200000)⟩⟩]
def state30 : List Endpoint := [⟨268, false, (73799/200000)⟩, ⟨789, true, (21971/125000)⟩, ⟨457, true, (149601/1000000)⟩, ⟨278, false, (593691/1000000)⟩, ⟨156, false, (274359/500000)⟩, ⟨146, false, (225773/500000)⟩, ⟨268, true, (58679/500000)⟩, ⟨368, true, (3231/25000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [3, 85, 6, 14, 55, 2, 92], ⟨456, true, (140253/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [76, 2, 100, 25, 112, 58, 108], ⟨17, true, (61771/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [77, 3, 101, 26, 53, 107], ⟨79, true, (99111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [62, 18, 98, 52, 115, 61, 63], ⟨26, true, (34551/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [63, 19, 99, 53, 23, 36, 2], ⟨16, true, (204153/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [64, 20, 100, 54, 64], ⟨346, false, (11793/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [11, 94, 21, 96, 64, 117, 2], ⟨27, true, (74491/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [12, 95, 22, 97, 109, 35], ⟨267, false, (255989/1000000)⟩⟩]
def state31 : List Endpoint := [⟨267, false, (255989/1000000)⟩, ⟨27, true, (74491/500000)⟩, ⟨346, false, (11793/31250)⟩, ⟨16, true, (204153/1000000)⟩, ⟨26, true, (34551/250000)⟩, ⟨79, true, (99111/1000000)⟩, ⟨17, true, (61771/500000)⟩, ⟨456, true, (140253/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨267, false, (255989/1000000)⟩, ⟨27, true, (74491/500000)⟩, ⟨346, false, (11793/31250)⟩, ⟨16, true, (204153/1000000)⟩, ⟨26, true, (34551/250000)⟩, ⟨79, true, (99111/1000000)⟩, ⟨17, true, (61771/500000)⟩, ⟨456, true, (140253/1000000)⟩, ⟨268, false, (73799/200000)⟩, ⟨789, true, (21971/125000)⟩, ⟨457, true, (149601/1000000)⟩, ⟨156, false, (274359/500000)⟩, ⟨146, false, (225773/500000)⟩, ⟨368, true, (3231/25000)⟩, ⟨579, true, (7587/62500)⟩, ⟨478, true, (31967/200000)⟩, ⟨469, true, (66709/250000)⟩, ⟨269, false, (90189/200000)⟩, ⟨237, true, (192453/1000000)⟩, ⟨236, true, (122463/1000000)⟩, ⟨267, true, (8231/62500)⟩, ⟨467, true, (132513/1000000)⟩, ⟨567, true, (57201/500000)⟩, ⟨134, false, (436243/500000)⟩, ⟨13, true, (78033/250000)⟩, ⟨149, true, (159491/1000000)⟩, ⟨129, true, (159453/1000000)⟩, ⟨169, true, (58017/200000)⟩, ⟨247, false, (565999/1000000)⟩, ⟨469, false, (468469/1000000)⟩, ⟨126, false, (58483/125000)⟩, ⟨479, true, (27187/125000)⟩, ⟨126, true, (275089/1000000)⟩, ⟨67, true, (31979/250000)⟩, ⟨127, true, (13591/62500)⟩, ⟨157, true, (3051/31250)⟩, ⟨257, true, (36789/250000)⟩, ⟨47, true, (20363/125000)⟩, ⟨689, true, (3957/25000)⟩, ⟨136, true, (39659/250000)⟩, ⟨36, true, (129609/1000000)⟩, ⟨248, true, (7603/62500)⟩, ⟨346, true, (118239/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨139, false, (34629896895003/50200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 34, 35, 36, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 56, 57, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 60, 21, 62, 23, 2], ⟨347, false, (295409/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 61, 22, 63, 70, 40], ⟨137, true, (21951/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [14, 62, 23, 64, 46, 31], ⟨479, false, (185331/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 63, 25, 38, 85, 27, 43], ⟨37, true, (118273/500000)⟩⟩, ⟨.polynomial 62, [8, 85, 78], ⟨24, true, (81051/250000)⟩⟩, ⟨.polynomial 94, [42, 11, 67], ⟨14, true, (189723/500000)⟩⟩, ⟨.polynomial 85, [43, 11, 37], ⟨49, true, (479511/1000000)⟩⟩, ⟨.polynomial 63, [87, 13, 42], ⟨15, true, (157087/500000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (157087/500000)⟩, ⟨49, true, (479511/1000000)⟩, ⟨14, true, (189723/500000)⟩, ⟨24, true, (81051/250000)⟩, ⟨37, true, (118273/500000)⟩, ⟨479, false, (185331/500000)⟩, ⟨137, true, (21951/125000)⟩, ⟨347, false, (295409/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [11, 86, 67], ⟨18, true, (390153/1000000)⟩⟩, ⟨.polynomial 86, [42, 14, 65], ⟨69, true, (320027/1000000)⟩⟩, ⟨.polynomial 65, [28, 81, 75], ⟨239, true, (378453/1000000)⟩⟩, ⟨.polynomial 66, [85, 83, 18], ⟨245, true, (326253/1000000)⟩⟩, ⟨.polynomial 87, [48, 83, 26], ⟨259, true, (90387/250000)⟩⟩, ⟨.polynomial 67, [33, 84, 69], ⟨269, true, (4964/15625)⟩⟩, ⟨.polynomial 68, [56, 80, 30], ⟨349, true, (19123/40000)⟩⟩, ⟨.polynomial 95, [54, 28, 74], ⟨138, true, (95219/250000)⟩⟩]
def state33 : List Endpoint := [⟨138, true, (95219/250000)⟩, ⟨349, true, (19123/40000)⟩, ⟨269, true, (4964/15625)⟩, ⟨259, true, (90387/250000)⟩, ⟨245, true, (326253/1000000)⟩, ⟨239, true, (378453/1000000)⟩, ⟨69, true, (320027/1000000)⟩, ⟨18, true, (390153/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 69, [83, 29, 73], ⟨378, true, (7881/25000)⟩⟩, ⟨.polynomial 70, [30, 83, 55], ⟨389, true, (9513/25000)⟩⟩, ⟨.polynomial 71, [80, 39, 78], ⟨146, true, (318513/1000000)⟩⟩, ⟨.polynomial 72, [81, 34, 77], ⟨148, true, (69167/200000)⟩⟩, ⟨.polynomial 5, [15, 46, 103, 93, 70], ⟨29, true, (16577/125000)⟩⟩, ⟨.polynomial 75, [97, 94, 10, 62, 68], ⟨234, true, (126161/1000000)⟩⟩, ⟨.polynomial 76, [17, 85, 15, 10, 71], ⟨45, true, (42577/200000)⟩⟩, ⟨.polynomial 9, [1, 4, 97, 92, 73], ⟨346, true, (59741/500000)⟩⟩]
def state34 : List Endpoint := [⟨346, true, (59741/500000)⟩, ⟨45, true, (42577/200000)⟩, ⟨234, true, (126161/1000000)⟩, ⟨29, true, (16577/125000)⟩, ⟨148, true, (69167/200000)⟩, ⟨146, true, (318513/1000000)⟩, ⟨389, true, (9513/25000)⟩, ⟨378, true, (7881/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [2, 4, 99, 92, 47], ⟨248, true, (61991/500000)⟩⟩, ⟨.polynomial 88, [13, 50, 100, 88, 74], ⟨145, true, (133003/1000000)⟩⟩, ⟨.polynomial 96, [100, 53, 12, 7, 56], ⟨469, true, (273943/1000000)⟩⟩, ⟨.polynomial 97, [61, 83, 98, 87, 27], ⟨179, true, (112787/1000000)⟩⟩, ⟨.polynomial 90, [104, 18, 10, 32, 17, 106, 75], ⟨36, true, (134111/1000000)⟩⟩, ⟨.polynomial 78, [89, 7, 96, 104, 27, 103, 57], ⟨136, true, (5113/31250)⟩⟩, ⟨.polynomial 79, [87, 103, 39, 104, 86, 5, 58], ⟨689, true, (40821/250000)⟩⟩, ⟨.polynomial 98, [11, 50, 15, 105, 99, 63, 54], ⟨268, true, (59231/500000)⟩⟩]
def state35 : List Endpoint := [⟨268, true, (59231/500000)⟩, ⟨689, true, (40821/250000)⟩, ⟨136, true, (5113/31250)⟩, ⟨36, true, (134111/1000000)⟩, ⟨179, true, (112787/1000000)⟩, ⟨469, true, (273943/1000000)⟩, ⟨145, true, (133003/1000000)⟩, ⟨248, true, (61991/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 80, [9, 30, 42, 56, 112, 101, 78], ⟨47, true, (169563/1000000)⟩⟩, ⟨.polynomial 31, [95, 15, 91, 18, 13, 98, 78], ⟨478, true, (81187/500000)⟩⟩, ⟨.polynomial 81, [116, 65, 114, 19, 30, 97, 88], ⟨357, true, (110863/500000)⟩⟩, ⟨.polynomial 82, [30, 49, 108, 115, 14, 45, 89], ⟨257, true, (29977/200000)⟩⟩, ⟨.polynomial 91, [24, 8, 99, 70, 23, 98, 85], ⟨157, true, (103417/1000000)⟩⟩, ⟨.polynomial 35, [111, 9, 23, 99, 110, 97, 66], ⟨127, true, (223231/1000000)⟩⟩, ⟨.polynomial 36, [120, 98, 30, 105, 62, 60, 84], ⟨67, true, (130951/1000000)⟩⟩, ⟨.polynomial 99, [34, 11, 33, 110, 122, 70, 89], ⟨79, true, (3283/31250)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (3283/31250)⟩, ⟨67, true, (130951/1000000)⟩, ⟨127, true, (223231/1000000)⟩, ⟨157, true, (103417/1000000)⟩, ⟨257, true, (29977/200000)⟩, ⟨357, true, (110863/500000)⟩, ⟨478, true, (81187/500000)⟩, ⟨47, true, (169563/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨79, true, (3283/31250)⟩, ⟨67, true, (130951/1000000)⟩, ⟨127, true, (223231/1000000)⟩, ⟨157, true, (103417/1000000)⟩, ⟨257, true, (29977/200000)⟩, ⟨357, true, (110863/500000)⟩, ⟨478, true, (81187/500000)⟩, ⟨47, true, (169563/1000000)⟩, ⟨268, true, (59231/500000)⟩, ⟨689, true, (40821/250000)⟩, ⟨136, true, (5113/31250)⟩, ⟨36, true, (134111/1000000)⟩, ⟨179, true, (112787/1000000)⟩, ⟨469, true, (273943/1000000)⟩, ⟨145, true, (133003/1000000)⟩, ⟨248, true, (61991/500000)⟩, ⟨346, true, (59741/500000)⟩, ⟨146, true, (318513/1000000)⟩, ⟨378, true, (7881/25000)⟩, ⟨269, true, (4964/15625)⟩, ⟨245, true, (326253/1000000)⟩, ⟨239, true, (378453/1000000)⟩, ⟨18, true, (390153/1000000)⟩, ⟨24, true, (81051/250000)⟩, ⟨479, false, (185331/500000)⟩, ⟨347, false, (295409/500000)⟩, ⟨27, true, (74491/500000)⟩, ⟨26, true, (34551/250000)⟩, ⟨17, true, (61771/500000)⟩, ⟨456, true, (140253/1000000)⟩, ⟨268, false, (73799/200000)⟩, ⟨789, true, (21971/125000)⟩, ⟨457, true, (149601/1000000)⟩, ⟨146, false, (225773/500000)⟩, ⟨579, true, (7587/62500)⟩, ⟨269, false, (90189/200000)⟩, ⟨267, true, (8231/62500)⟩, ⟨126, false, (58483/125000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 23, 26, 28, 29, 31, 35, 37, 39, 41, 44, 46, 47, 48, 49, 50, 52, 54, 57, 60, 70, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 39, [69, 50, 17, 65, 68, 12, 24], ⟨126, true, (14117/50000)⟩⟩, ⟨.polynomial 39, [70, 51, 18, 66, 69, 13, 38], ⟨479, true, (111841/500000)⟩⟩, ⟨.polynomial 41, [9, 30, 58], ⟨14, true, (77221/200000)⟩⟩, ⟨.polynomial 42, [10, 3, 1], ⟨49, true, (498301/1000000)⟩⟩, ⟨.polynomial 92, [78, 32, 7], ⟨15, true, (319959/1000000)⟩⟩, ⟨.polynomial 44, [6, 77, 56], ⟨78, true, (316951/1000000)⟩⟩, ⟨.polynomial 45, [7, 6, 56], ⟨69, true, (329007/1000000)⟩⟩, ⟨.polynomial 48, [51, 75, 24], ⟨126, false, (232491/500000)⟩⟩]
def state37 : List Endpoint := [⟨126, false, (232491/500000)⟩, ⟨69, true, (329007/1000000)⟩, ⟨78, true, (316951/1000000)⟩, ⟨15, true, (319959/1000000)⟩, ⟨49, true, (498301/1000000)⟩, ⟨14, true, (77221/200000)⟩, ⟨479, true, (111841/500000)⟩, ⟨126, true, (14117/50000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [76, 51, 27], ⟨469, false, (465799/1000000)⟩⟩, ⟨.polynomial 84, [52, 74, 7], ⟨247, false, (559813/1000000)⟩⟩, ⟨.polynomial 100, [14, 12, 13], ⟨125, true, (476533/1000000)⟩⟩, ⟨.polynomial 51, [15, 76, 45], ⟨259, true, (364277/1000000)⟩⟩, ⟨.polynomial 52, [48, 20, 63], ⟨278, true, (171579/500000)⟩⟩, ⟨.polynomial 101, [29, 73, 26], ⟨349, true, (19457/40000)⟩⟩, ⟨.polynomial 56, [70, 20, 66], ⟨148, true, (174187/500000)⟩⟩, ⟨.polynomial 93, [69, 27, 65], ⟨169, true, (298787/1000000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (298787/1000000)⟩, ⟨148, true, (174187/500000)⟩, ⟨349, true, (19457/40000)⟩, ⟨278, true, (171579/500000)⟩, ⟨259, true, (364277/1000000)⟩, ⟨125, true, (476533/1000000)⟩, ⟨247, false, (559813/1000000)⟩, ⟨469, false, (465799/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 58, [0, 51], ⟨129, true, (167079/1000000)⟩⟩, ⟨.polynomial 59, [1, 50], ⟨149, true, (20863/125000)⟩⟩, ⟨.polynomial 60, [13], ⟨13, true, (319959/1000000)⟩⟩, ⟨.polynomial 61, [33], ⟨134, false, (866997/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [69, 36, 95, 31, 94, 25, 52], ⟨567, true, (116673/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [68, 24, 49, 95, 44, 41, 90], ⟨247, true, (75339/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [69, 25, 50, 96, 97, 51, 39], ⟨467, true, (66811/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [69, 57, 23, 97, 50, 89, 42], ⟨267, true, (8311/62500)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (8311/62500)⟩, ⟨467, true, (66811/500000)⟩, ⟨247, true, (75339/200000)⟩, ⟨567, true, (116673/1000000)⟩, ⟨134, false, (866997/1000000)⟩, ⟨13, true, (319959/1000000)⟩, ⟨149, true, (20863/125000)⟩, ⟨129, true, (167079/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 33, 17, 96, 102, 94, 45], ⟨236, true, (123287/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 56, 25, 19, 103, 95, 46], ⟨237, true, (196223/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [70, 43, 25, 94, 69, 9], ⟨269, false, (223627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [71, 83, 29, 5, 71], ⟨127, false, (1017/2500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [72, 84, 30, 6, 43, 13], ⟨478, true, (162877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 85, 31, 7, 17, 86, 84], ⟨579, true, (121783/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 7, 6, 98, 100, 92, 48], ⟨368, true, (406/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [74, 44, 50, 99, 46, 95], ⟨268, true, (4743/40000)⟩⟩]
def state40 : List Endpoint := [⟨268, true, (4743/40000)⟩, ⟨368, true, (406/3125)⟩, ⟨579, true, (121783/1000000)⟩, ⟨478, true, (162877/1000000)⟩, ⟨127, false, (1017/2500)⟩, ⟨269, false, (223627/500000)⟩, ⟨237, true, (196223/1000000)⟩, ⟨236, true, (123287/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [75, 45, 51, 100, 76, 14], ⟨146, false, (448089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [76, 46, 52, 101, 75, 71, 88], ⟨156, false, (273547/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [7, 84, 99, 10, 64, 75], ⟨278, false, (588713/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [8, 85, 100, 11, 55, 64, 92], ⟨457, true, (151327/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [9, 86, 101, 12, 104, 27], ⟨467, false, (252749/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 87, 102, 13, 101, 46], ⟨789, true, (178259/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 89, 6, 14, 3], ⟨268, false, (362737/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 90, 7, 15, 59, 3, 97], ⟨456, true, (28319/200000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (28319/200000)⟩, ⟨268, false, (362737/1000000)⟩, ⟨789, true, (178259/1000000)⟩, ⟨467, false, (252749/1000000)⟩, ⟨457, true, (151327/1000000)⟩, ⟨278, false, (588713/1000000)⟩, ⟨156, false, (273547/500000)⟩, ⟨146, false, (448089/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [81, 2, 105, 27, 117, 62, 113], ⟨17, true, (124529/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [66, 18, 102, 57, 119, 64, 67], ⟨26, true, (70357/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [67, 19, 103, 58, 23, 39, 1], ⟨16, true, (104951/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [68, 20, 104, 59, 68], ⟨346, false, (91049/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [11, 98, 21, 100, 67, 121, 2], ⟨27, true, (18861/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 99, 22, 101, 25, 1], ⟨347, false, (582699/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 100, 23, 102, 109, 56], ⟨137, true, (44499/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [14, 101, 24, 103, 86, 38], ⟨479, false, (368577/1000000)⟩⟩]
def state42 : List Endpoint := [⟨479, false, (368577/1000000)⟩, ⟨137, true, (44499/250000)⟩, ⟨347, false, (582699/1000000)⟩, ⟨27, true, (18861/125000)⟩, ⟨346, false, (91049/250000)⟩, ⟨16, true, (104951/500000)⟩, ⟨26, true, (70357/500000)⟩, ⟨17, true, (124529/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨479, false, (368577/1000000)⟩, ⟨137, true, (44499/250000)⟩, ⟨347, false, (582699/1000000)⟩, ⟨27, true, (18861/125000)⟩, ⟨16, true, (104951/500000)⟩, ⟨26, true, (70357/500000)⟩, ⟨17, true, (124529/1000000)⟩, ⟨456, true, (28319/200000)⟩, ⟨268, false, (362737/1000000)⟩, ⟨789, true, (178259/1000000)⟩, ⟨467, false, (252749/1000000)⟩, ⟨457, true, (151327/1000000)⟩, ⟨156, false, (273547/500000)⟩, ⟨146, false, (448089/1000000)⟩, ⟨268, true, (4743/40000)⟩, ⟨368, true, (406/3125)⟩, ⟨579, true, (121783/1000000)⟩, ⟨478, true, (162877/1000000)⟩, ⟨127, false, (1017/2500)⟩, ⟨269, false, (223627/500000)⟩, ⟨237, true, (196223/1000000)⟩, ⟨236, true, (123287/1000000)⟩, ⟨267, true, (8311/62500)⟩, ⟨467, true, (66811/500000)⟩, ⟨247, true, (75339/200000)⟩, ⟨567, true, (116673/1000000)⟩, ⟨134, false, (866997/1000000)⟩, ⟨13, true, (319959/1000000)⟩, ⟨149, true, (20863/125000)⟩, ⟨169, true, (298787/1000000)⟩, ⟨349, true, (19457/40000)⟩, ⟨125, true, (476533/1000000)⟩, ⟨247, false, (559813/1000000)⟩, ⟨469, false, (465799/1000000)⟩, ⟨126, false, (232491/500000)⟩, ⟨69, true, (329007/1000000)⟩, ⟨49, true, (498301/1000000)⟩, ⟨479, true, (111841/500000)⟩, ⟨126, true, (14117/50000)⟩, ⟨127, true, (223231/1000000)⟩, ⟨157, true, (103417/1000000)⟩, ⟨257, true, (29977/200000)⟩, ⟨47, true, (169563/1000000)⟩, ⟨689, true, (40821/250000)⟩, ⟨136, true, (5113/31250)⟩, ⟨36, true, (134111/1000000)⟩, ⟨248, true, (61991/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 37, 38, 39, 40, 41, 44, 46, 47, 50, 51, 52, 55, 57, 58, 59, 63, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 63, 25, 40, 85, 27, 45], ⟨37, true, (242067/1000000)⟩⟩, ⟨.polynomial 62, [6, 85, 78], ⟨24, true, (163357/500000)⟩⟩, ⟨.polynomial 94, [44, 8, 67], ⟨14, true, (96773/250000)⟩⟩, ⟨.polynomial 63, [86, 9, 43], ⟨15, true, (160473/500000)⟩⟩, ⟨.polynomial 64, [8, 85, 66], ⟨18, true, (197951/500000)⟩⟩, ⟨.polynomial 65, [25, 79, 73], ⟨239, true, (382223/1000000)⟩⟩, ⟨.polynomial 66, [83, 81, 13], ⟨245, true, (65519/200000)⟩⟩, ⟨.polynomial 87, [48, 81, 23], ⟨259, true, (91167/250000)⟩⟩]
def state43 : List Endpoint := [⟨259, true, (91167/250000)⟩, ⟨245, true, (65519/200000)⟩, ⟨239, true, (382223/1000000)⟩, ⟨18, true, (197951/500000)⟩, ⟨15, true, (160473/500000)⟩, ⟨14, true, (96773/250000)⟩, ⟨24, true, (163357/500000)⟩, ⟨37, true, (242067/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 67, [30, 82, 67], ⟨269, true, (4984/15625)⟩⟩, ⟨.polynomial 102, [31, 23, 69], ⟨278, true, (344551/1000000)⟩⟩, ⟨.polynomial 95, [54, 25, 72], ⟨138, true, (48317/125000)⟩⟩, ⟨.polynomial 69, [81, 26, 71], ⟨378, true, (3949/12500)⟩⟩, ⟨.polynomial 70, [27, 81, 55], ⟨389, true, (96551/250000)⟩⟩, ⟨.polynomial 71, [78, 36, 76], ⟨146, true, (159811/500000)⟩⟩, ⟨.polynomial 72, [79, 31, 75], ⟨148, true, (348877/1000000)⟩⟩, ⟨.polynomial 103, [13, 46, 101, 8, 68], ⟨25, true, (212387/1000000)⟩⟩]
def state44 : List Endpoint := [⟨25, true, (212387/1000000)⟩, ⟨148, true, (348877/1000000)⟩, ⟨146, true, (159811/500000)⟩, ⟨389, true, (96551/250000)⟩, ⟨378, true, (3949/12500)⟩, ⟨138, true, (48317/125000)⟩, ⟨278, true, (344551/1000000)⟩, ⟨269, true, (4984/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 75, [95, 92, 10, 62, 66], ⟨234, true, (63851/500000)⟩⟩, ⟨.polynomial 76, [15, 83, 53, 10, 69], ⟨45, true, (55227/250000)⟩⟩, ⟨.polynomial 9, [1, 4, 95, 90, 71], ⟨346, true, (30051/250000)⟩⟩, ⟨.polynomial 10, [2, 4, 97, 90, 45], ⟨248, true, (12583/100000)⟩⟩, ⟨.polynomial 88, [13, 48, 98, 86, 72], ⟨145, true, (136017/1000000)⟩⟩, ⟨.polynomial 96, [98, 50, 12, 7, 55], ⟨469, true, (279019/1000000)⟩⟩, ⟨.polynomial 104, [46, 83, 12, 87, 40], ⟨478, true, (82443/500000)⟩⟩, ⟨.polynomial 89, [88, 82, 60, 86, 33], ⟨179, true, (29131/250000)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (29131/250000)⟩, ⟨478, true, (82443/500000)⟩, ⟨469, true, (279019/1000000)⟩, ⟨145, true, (136017/1000000)⟩, ⟨248, true, (12583/100000)⟩, ⟨346, true, (30051/250000)⟩, ⟨45, true, (55227/250000)⟩, ⟨234, true, (63851/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 90, [103, 59, 11, 29, 18, 105, 74], ⟨36, true, (68733/500000)⟩⟩, ⟨.polynomial 78, [88, 8, 95, 103, 26, 102, 57], ⟨136, true, (41519/250000)⟩⟩, ⟨.polynomial 79, [86, 102, 35, 103, 85, 6, 58], ⟨689, true, (165809/1000000)⟩⟩, ⟨.polynomial 98, [12, 48, 16, 104, 98, 65, 53], ⟨268, true, (60679/500000)⟩⟩, ⟨.polynomial 80, [10, 29, 39, 55, 111, 100, 77], ⟨47, true, (86869/500000)⟩⟩, ⟨.polynomial 105, [13, 66, 112, 105, 32, 95, 86], ⟨257, true, (6109/40000)⟩⟩, ⟨.polynomial 81, [115, 67, 113, 60, 29, 96, 87], ⟨357, true, (45461/200000)⟩⟩, ⟨.polynomial 91, [24, 7, 97, 70, 23, 96, 83], ⟨157, true, (10593/100000)⟩⟩]
def state46 : List Endpoint := [⟨157, true, (10593/100000)⟩, ⟨357, true, (45461/200000)⟩, ⟨257, true, (6109/40000)⟩, ⟨47, true, (86869/500000)⟩, ⟨268, true, (60679/500000)⟩, ⟨689, true, (165809/1000000)⟩, ⟨136, true, (41519/250000)⟩, ⟨36, true, (68733/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨157, true, (10593/100000)⟩, ⟨357, true, (45461/200000)⟩, ⟨257, true, (6109/40000)⟩, ⟨47, true, (86869/500000)⟩, ⟨268, true, (60679/500000)⟩, ⟨689, true, (165809/1000000)⟩, ⟨136, true, (41519/250000)⟩, ⟨36, true, (68733/500000)⟩, ⟨179, true, (29131/250000)⟩, ⟨478, true, (82443/500000)⟩, ⟨469, true, (279019/1000000)⟩, ⟨145, true, (136017/1000000)⟩, ⟨248, true, (12583/100000)⟩, ⟨346, true, (30051/250000)⟩, ⟨146, true, (159811/500000)⟩, ⟨378, true, (3949/12500)⟩, ⟨269, true, (4984/15625)⟩, ⟨245, true, (65519/200000)⟩, ⟨239, true, (382223/1000000)⟩, ⟨18, true, (197951/500000)⟩, ⟨15, true, (160473/500000)⟩, ⟨14, true, (96773/250000)⟩, ⟨24, true, (163357/500000)⟩, ⟨479, false, (368577/1000000)⟩, ⟨347, false, (582699/1000000)⟩, ⟨27, true, (18861/125000)⟩, ⟨26, true, (70357/500000)⟩, ⟨17, true, (124529/1000000)⟩, ⟨456, true, (28319/200000)⟩, ⟨268, false, (362737/1000000)⟩, ⟨789, true, (178259/1000000)⟩, ⟨457, true, (151327/1000000)⟩, ⟨146, false, (448089/1000000)⟩, ⟨579, true, (121783/1000000)⟩, ⟨269, false, (223627/500000)⟩, ⟨267, true, (8311/62500)⟩, ⟨567, true, (116673/1000000)⟩, ⟨13, true, (319959/1000000)⟩, ⟨469, false, (465799/1000000)⟩, ⟨126, false, (232491/500000)⟩, ⟨479, true, (111841/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 20, 23, 25, 26, 27, 28, 29, 30, 32, 34, 35, 37, 38, 39, 40, 41, 43, 45, 48, 51, 54, 57, 59, 65, 66, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [71, 8, 16, 59, 70, 57, 38], ⟨127, true, (28189/125000)⟩⟩, ⟨.polynomial 36, [80, 58, 21, 65, 38, 37, 44], ⟨67, true, (1669/12500)⟩⟩, ⟨.polynomial 99, [24, 10, 23, 70, 82, 42, 49], ⟨79, true, (1353/12500)⟩⟩, ⟨.polynomial 39, [75, 56, 17, 71, 74, 11, 26], ⟨126, true, (7129/25000)⟩⟩, ⟨.polynomial 39, [76, 57, 18, 72, 75, 12, 43], ⟨479, true, (226037/1000000)⟩⟩, ⟨.polynomial 41, [8, 32, 64], ⟨14, true, (391267/1000000)⟩⟩, ⟨.polynomial 42, [9, 3, 1], ⟨49, true, (101603/200000)⟩⟩, ⟨.polynomial 92, [84, 34, 7], ⟨15, true, (323459/1000000)⟩⟩]
def state47 : List Endpoint := [⟨15, true, (323459/1000000)⟩, ⟨49, true, (101603/200000)⟩, ⟨14, true, (391267/1000000)⟩, ⟨479, true, (226037/1000000)⟩, ⟨126, true, (7129/25000)⟩, ⟨79, true, (1353/12500)⟩, ⟨67, true, (1669/12500)⟩, ⟨127, true, (28189/125000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 44, [6, 83, 62], ⟨78, true, (1997/6250)⟩⟩, ⟨.polynomial 45, [7, 6, 62], ⟨69, true, (8369/25000)⟩⟩, ⟨.polynomial 48, [81, 6, 24], ⟨124, true, (348891/500000)⟩⟩, ⟨.polynomial 48, [58, 82, 25], ⟨126, false, (463873/1000000)⟩⟩, ⟨.polynomial 50, [83, 58, 28], ⟨469, false, (464519/1000000)⟩⟩, ⟨.polynomial 84, [59, 81, 8], ⟨247, false, (278729/500000)⟩⟩, ⟨.polynomial 100, [16, 13, 14], ⟨125, true, (484167/1000000)⟩⟩, ⟨.polynomial 51, [17, 83, 48], ⟨259, true, (91877/250000)⟩⟩]
def state48 : List Endpoint := [⟨259, true, (91877/250000)⟩, ⟨125, true, (484167/1000000)⟩, ⟨247, false, (278729/500000)⟩, ⟨469, false, (464519/1000000)⟩, ⟨126, false, (463873/1000000)⟩, ⟨124, true, (348891/500000)⟩, ⟨69, true, (8369/25000)⟩, ⟨78, true, (1997/6250)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 52, [51, 20, 70], ⟨278, true, (173667/500000)⟩⟩, ⟨.polynomial 101, [30, 80, 27], ⟨349, true, (492223/1000000)⟩⟩, ⟨.polynomial 56, [77, 27, 73], ⟨148, true, (175443/500000)⟩⟩, ⟨.polynomial 93, [76, 27, 72], ⟨169, true, (75631/250000)⟩⟩, ⟨.polynomial 58, [0, 54], ⟨129, true, (8513/50000)⟩⟩, ⟨.polynomial 59, [1, 53], ⟨149, true, (85007/500000)⟩⟩, ⟨.polynomial 60, [14], ⟨13, true, (323459/1000000)⟩⟩, ⟨.polynomial 61, [34], ⟨134, false, (863983/1000000)⟩⟩]
def state49 : List Endpoint := [⟨134, false, (863983/1000000)⟩, ⟨13, true, (323459/1000000)⟩, ⟨149, true, (85007/500000)⟩, ⟨129, true, (8513/50000)⟩, ⟨169, true, (75631/250000)⟩, ⟨148, true, (175443/500000)⟩, ⟨349, true, (492223/1000000)⟩, ⟨278, true, (173667/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [76, 37, 102, 31, 101, 25, 55], ⟨567, true, (58909/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [75, 25, 52, 102, 47, 42, 14], ⟨247, true, (379167/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [76, 26, 53, 103, 104, 54, 40], ⟨467, true, (67051/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [76, 60, 24, 104, 53, 96, 43], ⟨267, true, (66823/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [76, 33, 18, 103, 109, 101, 46], ⟨236, true, (123687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [77, 59, 26, 20, 110, 102, 47], ⟨237, true, (99217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [77, 44, 26, 101, 76, 9], ⟨269, false, (445807/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [78, 90, 30, 5, 78], ⟨127, false, (50541/125000)⟩⟩]
def state50 : List Endpoint := [⟨127, false, (50541/125000)⟩, ⟨269, false, (445807/1000000)⟩, ⟨237, true, (99217/500000)⟩, ⟨236, true, (123687/1000000)⟩, ⟨267, true, (66823/500000)⟩, ⟨467, true, (67051/500000)⟩, ⟨247, true, (379167/1000000)⟩, ⟨567, true, (58909/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [79, 91, 31, 6, 44, 13], ⟨478, true, (82571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 92, 32, 7, 17, 93, 91], ⟨579, true, (61063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 7, 6, 105, 107, 99, 49], ⟨368, true, (130189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [81, 45, 51, 106, 82, 13], ⟨146, false, (446479/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [82, 46, 52, 107, 81, 77, 94], ⟨156, false, (109263/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [6, 90, 105, 9, 66, 81], ⟨278, false, (293237/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 91, 106, 10, 55, 66, 98], ⟨457, true, (38019/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [8, 92, 107, 11, 110, 26], ⟨467, false, (15707/62500)⟩⟩]
def state51 : List Endpoint := [⟨467, false, (15707/62500)⟩, ⟨457, true, (38019/250000)⟩, ⟨278, false, (293237/500000)⟩, ⟨156, false, (109263/200000)⟩, ⟨146, false, (446479/1000000)⟩, ⟨368, true, (130189/1000000)⟩, ⟨579, true, (61063/500000)⟩, ⟨478, true, (82571/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨467, false, (15707/62500)⟩, ⟨457, true, (38019/250000)⟩, ⟨278, false, (293237/500000)⟩, ⟨156, false, (109263/200000)⟩, ⟨146, false, (446479/1000000)⟩, ⟨368, true, (130189/1000000)⟩, ⟨579, true, (61063/500000)⟩, ⟨478, true, (82571/500000)⟩, ⟨127, false, (50541/125000)⟩, ⟨269, false, (445807/1000000)⟩, ⟨237, true, (99217/500000)⟩, ⟨236, true, (123687/1000000)⟩, ⟨267, true, (66823/500000)⟩, ⟨467, true, (67051/500000)⟩, ⟨247, true, (379167/1000000)⟩, ⟨567, true, (58909/500000)⟩, ⟨134, false, (863983/1000000)⟩, ⟨13, true, (323459/1000000)⟩, ⟨149, true, (85007/500000)⟩, ⟨169, true, (75631/250000)⟩, ⟨349, true, (492223/1000000)⟩, ⟨278, true, (173667/500000)⟩, ⟨125, true, (484167/1000000)⟩, ⟨247, false, (278729/500000)⟩, ⟨469, false, (464519/1000000)⟩, ⟨126, false, (463873/1000000)⟩, ⟨124, true, (348891/500000)⟩, ⟨69, true, (8369/25000)⟩, ⟨49, true, (101603/200000)⟩, ⟨14, true, (391267/1000000)⟩, ⟨479, true, (226037/1000000)⟩, ⟨126, true, (7129/25000)⟩, ⟨127, true, (28189/125000)⟩, ⟨157, true, (10593/100000)⟩, ⟨257, true, (6109/40000)⟩, ⟨47, true, (86869/500000)⟩, ⟨268, true, (60679/500000)⟩, ⟨689, true, (165809/1000000)⟩, ⟨136, true, (41519/250000)⟩, ⟨36, true, (68733/500000)⟩, ⟨248, true, (12583/100000)⟩, ⟨346, true, (30051/250000)⟩, ⟨245, true, (65519/200000)⟩, ⟨18, true, (197951/500000)⟩, ⟨24, true, (163357/500000)⟩, ⟨347, false, (582699/1000000)⟩, ⟨27, true, (18861/125000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 39, 40, 42, 43, 44, 45, 46, 47, 52, 53, 57, 59, 62, 64, 65, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 59, 74, 12, 73, 37], ⟨789, true, (35873/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 61, 37, 13, 3], ⟨268, false, (89957/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 62, 38, 14, 44, 3, 69], ⟨456, true, (5697/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [53, 2, 77, 24, 87, 46, 83], ⟨17, true, (125139/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [49, 17, 74, 45, 89, 48, 50], ⟨26, true, (71121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [50, 18, 75, 46, 22, 34, 1], ⟨16, true, (106627/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [51, 19, 76, 47, 51], ⟨346, false, (355597/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [11, 70, 20, 72, 51, 91, 2], ⟨27, true, (75969/500000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (75969/500000)⟩, ⟨346, false, (355597/1000000)⟩, ⟨16, true, (106627/500000)⟩, ⟨26, true, (71121/500000)⟩, ⟨17, true, (125139/1000000)⟩, ⟨456, true, (5697/40000)⟩, ⟨268, false, (89957/250000)⟩, ⟨789, true, (35873/200000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [12, 71, 21, 73, 37, 2], ⟨17, true, (125919/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [13, 72, 22, 74, 25, 2], ⟨347, false, (144531/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [14, 73, 23, 75, 82, 48], ⟨137, true, (3583/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [15, 74, 24, 76, 59, 35], ⟨479, false, (73519/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [15, 75, 27, 45, 95, 29, 51], ⟨37, true, (122713/500000)⟩⟩, ⟨.polynomial 62, [8, 95, 89], ⟨24, true, (164121/500000)⟩⟩, ⟨.polynomial 94, [49, 5, 79], ⟨14, true, (392657/1000000)⟩⟩, ⟨.polynomial 63, [96, 6, 48], ⟨15, true, (324849/1000000)⟩⟩]
def state53 : List Endpoint := [⟨15, true, (324849/1000000)⟩, ⟨14, true, (392657/1000000)⟩, ⟨24, true, (164121/500000)⟩, ⟨37, true, (122713/500000)⟩, ⟨479, false, (73519/200000)⟩, ⟨137, true, (3583/20000)⟩, ⟨347, false, (144531/250000)⟩, ⟨17, true, (125919/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 65, [26, 90, 84], ⟨239, true, (192217/500000)⟩⟩, ⟨.polynomial 66, [93, 92, 14], ⟨245, true, (13137/40000)⟩⟩, ⟨.polynomial 106, [32, 92, 48], ⟨249, true, (174551/250000)⟩⟩, ⟨.polynomial 87, [53, 93, 25], ⟨259, true, (367851/1000000)⟩⟩, ⟨.polynomial 67, [32, 94, 79], ⟨269, true, (159823/500000)⟩⟩, ⟨.polynomial 102, [33, 57, 81], ⟨278, true, (87001/250000)⟩⟩, ⟨.polynomial 95, [60, 27, 84], ⟨138, true, (77853/200000)⟩⟩, ⟨.polynomial 69, [93, 28, 83], ⟨378, true, (316189/1000000)⟩⟩]
def state54 : List Endpoint := [⟨378, true, (316189/1000000)⟩, ⟨138, true, (77853/200000)⟩, ⟨278, true, (87001/250000)⟩, ⟨269, true, (159823/500000)⟩, ⟨259, true, (367851/1000000)⟩, ⟨249, true, (174551/250000)⟩, ⟨245, true, (13137/40000)⟩, ⟨239, true, (192217/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 70, [29, 93, 61], ⟨389, true, (194499/500000)⟩⟩, ⟨.polynomial 71, [90, 38, 88], ⟨146, true, (160051/500000)⟩⟩, ⟨.polynomial 72, [91, 33, 87], ⟨148, true, (175571/500000)⟩⟩, ⟨.polynomial 103, [13, 49, 111, 9, 80], ⟨25, true, (43233/200000)⟩⟩, ⟨.polynomial 75, [105, 9, 11, 68, 78], ⟨234, true, (16159/125000)⟩⟩, ⟨.polynomial 76, [15, 95, 57, 11, 81], ⟨45, true, (112591/500000)⟩⟩, ⟨.polynomial 9, [1, 4, 106, 102, 83], ⟨346, true, (120847/1000000)⟩⟩, ⟨.polynomial 10, [2, 4, 57, 102, 47], ⟨248, true, (3989/31250)⟩⟩]
def state55 : List Endpoint := [⟨248, true, (3989/31250)⟩, ⟨346, true, (120847/1000000)⟩, ⟨45, true, (112591/500000)⟩, ⟨234, true, (16159/125000)⟩, ⟨25, true, (43233/200000)⟩, ⟨148, true, (175571/500000)⟩, ⟨146, true, (160051/500000)⟩, ⟨389, true, (194499/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 88, [14, 50, 58, 98, 84], ⟨145, true, (68871/500000)⟩⟩, ⟨.polynomial 107, [18, 96, 27, 98, 37], ⟨17, true, (126209/1000000)⟩⟩, ⟨.polynomial 96, [110, 53, 13, 8, 59], ⟨469, true, (281227/1000000)⟩⟩, ⟨.polynomial 104, [49, 96, 13, 100, 43], ⟨478, true, (167257/1000000)⟩⟩, ⟨.polynomial 89, [101, 95, 66, 99, 36], ⟨179, true, (59031/500000)⟩⟩, ⟨.polynomial 90, [114, 64, 12, 32, 20, 116, 87], ⟨36, true, (69719/500000)⟩⟩, ⟨.polynomial 78, [101, 9, 108, 64, 27, 114, 61], ⟨136, true, (167863/1000000)⟩⟩, ⟨.polynomial 79, [99, 20, 38, 115, 98, 7, 62], ⟨689, true, (167699/1000000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (167699/1000000)⟩, ⟨136, true, (167863/1000000)⟩, ⟨36, true, (69719/500000)⟩, ⟨179, true, (59031/500000)⟩, ⟨478, true, (167257/1000000)⟩, ⟨469, true, (281227/1000000)⟩, ⟨17, true, (126209/1000000)⟩, ⟨145, true, (68871/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨689, true, (167699/1000000)⟩, ⟨136, true, (167863/1000000)⟩, ⟨36, true, (69719/500000)⟩, ⟨179, true, (59031/500000)⟩, ⟨478, true, (167257/1000000)⟩, ⟨469, true, (281227/1000000)⟩, ⟨17, true, (126209/1000000)⟩, ⟨145, true, (68871/500000)⟩, ⟨248, true, (3989/31250)⟩, ⟨346, true, (120847/1000000)⟩, ⟨45, true, (112591/500000)⟩, ⟨25, true, (43233/200000)⟩, ⟨148, true, (175571/500000)⟩, ⟨146, true, (160051/500000)⟩, ⟨378, true, (316189/1000000)⟩, ⟨138, true, (77853/200000)⟩, ⟨269, true, (159823/500000)⟩, ⟨259, true, (367851/1000000)⟩, ⟨249, true, (174551/250000)⟩, ⟨245, true, (13137/40000)⟩, ⟨239, true, (192217/500000)⟩, ⟨15, true, (324849/1000000)⟩, ⟨14, true, (392657/1000000)⟩, ⟨24, true, (164121/500000)⟩, ⟨37, true, (122713/500000)⟩, ⟨479, false, (73519/200000)⟩, ⟨137, true, (3583/20000)⟩, ⟨347, false, (144531/250000)⟩, ⟨27, true, (75969/500000)⟩, ⟨26, true, (71121/500000)⟩, ⟨456, true, (5697/40000)⟩, ⟨268, false, (89957/250000)⟩, ⟨789, true, (35873/200000)⟩, ⟨457, true, (38019/250000)⟩, ⟨146, false, (446479/1000000)⟩, ⟨579, true, (61063/500000)⟩, ⟨269, false, (445807/1000000)⟩, ⟨236, true, (123687/1000000)⟩, ⟨567, true, (58909/500000)⟩, ⟨134, false, (863983/1000000)⟩, ⟨13, true, (323459/1000000)⟩, ⟨349, true, (492223/1000000)⟩, ⟨469, false, (464519/1000000)⟩, ⟨126, false, (463873/1000000)⟩, ⟨124, true, (348891/500000)⟩, ⟨479, true, (226037/1000000)⟩, ⟨126, true, (7129/25000)⟩, ⟨127, true, (28189/125000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 37, 38, 39, 41, 44, 46, 49, 51, 55, 56, 57, 60, 64, 65, 66, 70, 71, 72, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 98, [12, 37, 15, 77, 72, 46, 39], ⟨268, true, (7679/62500)⟩⟩, ⟨.polynomial 80, [11, 27, 34, 41, 82, 74, 51], ⟨47, true, (21973/125000)⟩⟩, ⟨.polynomial 105, [13, 47, 83, 20, 30, 69, 60], ⟨257, true, (154957/1000000)⟩⟩, ⟨.polynomial 81, [86, 48, 84, 44, 27, 70, 61], ⟨357, true, (114933/500000)⟩⟩, ⟨.polynomial 91, [23, 7, 71, 51, 21, 70, 57], ⟨157, true, (26799/250000)⟩⟩, ⟨.polynomial 35, [82, 8, 21, 71, 23, 69, 47], ⟨127, true, (227417/1000000)⟩⟩, ⟨.polynomial 36, [89, 70, 27, 77, 46, 44, 56], ⟨67, true, (67411/500000)⟩⟩, ⟨.polynomial 99, [30, 10, 29, 82, 91, 52, 61], ⟨79, true, (109859/1000000)⟩⟩]
def state57 : List Endpoint := [⟨79, true, (109859/1000000)⟩, ⟨67, true, (67411/500000)⟩, ⟨127, true, (227417/1000000)⟩, ⟨157, true, (26799/250000)⟩, ⟨357, true, (114933/500000)⟩, ⟨257, true, (154957/1000000)⟩, ⟨47, true, (21973/125000)⟩, ⟨268, true, (7679/62500)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 39, [52, 68, 21, 83, 85, 11, 33], ⟨126, true, (287389/1000000)⟩⟩, ⟨.polynomial 39, [53, 69, 22, 84, 86, 12, 52], ⟨479, true, (227741/1000000)⟩⟩, ⟨.polynomial 41, [8, 16, 76], ⟨14, true, (394993/1000000)⟩⟩, ⟨.polynomial 42, [9, 3, 1], ⟨49, true, (64173/125000)⟩⟩, ⟨.polynomial 92, [93, 18, 7], ⟨15, true, (65281/200000)⟩⟩, ⟨.polynomial 44, [6, 93, 74], ⟨78, true, (160411/500000)⟩⟩, ⟨.polynomial 45, [7, 6, 74], ⟨69, true, (337681/1000000)⟩⟩, ⟨.polynomial 48, [92, 6, 28], ⟨124, true, (700491/1000000)⟩⟩]
def state58 : List Endpoint := [⟨124, true, (700491/1000000)⟩, ⟨69, true, (337681/1000000)⟩, ⟨78, true, (160411/500000)⟩, ⟨15, true, (65281/200000)⟩, ⟨49, true, (64173/125000)⟩, ⟨14, true, (394993/1000000)⟩, ⟨479, true, (227741/1000000)⟩, ⟨126, true, (287389/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 48, [70, 93, 29], ⟨126, false, (463393/1000000)⟩⟩, ⟨.polynomial 50, [94, 70, 33], ⟨469, false, (463849/1000000)⟩⟩, ⟨.polynomial 84, [71, 93, 8], ⟨247, false, (277877/500000)⟩⟩, ⟨.polynomial 100, [16, 13, 14], ⟨125, true, (48957/100000)⟩⟩, ⟨.polynomial 51, [17, 95, 55], ⟨259, true, (370083/1000000)⟩⟩, ⟨.polynomial 101, [30, 91, 26], ⟨349, true, (247537/500000)⟩⟩, ⟨.polynomial 56, [88, 26, 84], ⟨148, true, (353257/1000000)⟩⟩, ⟨.polynomial 93, [87, 26, 83], ⟨169, true, (152031/500000)⟩⟩]
def state59 : List Endpoint := [⟨169, true, (152031/500000)⟩, ⟨148, true, (353257/1000000)⟩, ⟨349, true, (247537/500000)⟩, ⟨259, true, (370083/1000000)⟩, ⟨125, true, (48957/100000)⟩, ⟨247, false, (277877/500000)⟩, ⟨469, false, (463849/1000000)⟩, ⟨126, false, (463393/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 58, [0, 60], ⟨129, true, (42889/250000)⟩⟩, ⟨.polynomial 59, [1, 59], ⟨149, true, (42839/250000)⟩⟩, ⟨.polynomial 60, [13], ⟨13, true, (65281/200000)⟩⟩, ⟨.polynomial 61, [34], ⟨134, false, (431129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [87, 37, 110, 30, 109, 24, 61], ⟨567, true, (29593/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [86, 24, 35, 110, 52, 48, 13], ⟨247, true, (380731/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [87, 25, 36, 111, 112, 60, 43], ⟨467, true, (33613/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [87, 66, 23, 112, 60, 107, 47], ⟨267, true, (4189/31250)⟩⟩]
def state60 : List Endpoint := [⟨267, true, (4189/31250)⟩, ⟨467, true, (33613/250000)⟩, ⟨247, true, (380731/1000000)⟩, ⟨567, true, (29593/250000)⟩, ⟨134, false, (431129/500000)⟩, ⟨13, true, (65281/200000)⟩, ⟨149, true, (42839/250000)⟩, ⟨129, true, (42889/250000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨267, true, (4189/31250)⟩, ⟨467, true, (33613/250000)⟩, ⟨247, true, (380731/1000000)⟩, ⟨567, true, (29593/250000)⟩, ⟨134, false, (431129/500000)⟩, ⟨13, true, (65281/200000)⟩, ⟨149, true, (42839/250000)⟩, ⟨129, true, (42889/250000)⟩, ⟨169, true, (152031/500000)⟩, ⟨148, true, (353257/1000000)⟩, ⟨349, true, (247537/500000)⟩, ⟨259, true, (370083/1000000)⟩, ⟨125, true, (48957/100000)⟩, ⟨247, false, (277877/500000)⟩, ⟨469, false, (463849/1000000)⟩, ⟨126, false, (463393/1000000)⟩, ⟨69, true, (337681/1000000)⟩, ⟨78, true, (160411/500000)⟩, ⟨49, true, (64173/125000)⟩, ⟨14, true, (394993/1000000)⟩, ⟨479, true, (227741/1000000)⟩, ⟨126, true, (287389/1000000)⟩, ⟨79, true, (109859/1000000)⟩, ⟨127, true, (227417/1000000)⟩, ⟨157, true, (26799/250000)⟩, ⟨257, true, (154957/1000000)⟩, ⟨47, true, (21973/125000)⟩, ⟨268, true, (7679/62500)⟩, ⟨689, true, (167699/1000000)⟩, ⟨136, true, (167863/1000000)⟩, ⟨36, true, (69719/500000)⟩, ⟨469, true, (281227/1000000)⟩, ⟨17, true, (126209/1000000)⟩, ⟨248, true, (3989/31250)⟩, ⟨346, true, (120847/1000000)⟩, ⟨146, true, (160051/500000)⟩, ⟨378, true, (316189/1000000)⟩, ⟨269, true, (159823/500000)⟩, ⟨245, true, (13137/40000)⟩, ⟨239, true, (192217/500000)⟩, ⟨24, true, (164121/500000)⟩, ⟨347, false, (144531/250000)⟩, ⟨27, true, (75969/500000)⟩, ⟨456, true, (5697/40000)⟩, ⟨268, false, (89957/250000)⟩, ⟨789, true, (35873/200000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 37, 38, 40, 41, 45, 46, 48, 51, 52, 55, 59, 60, 62, 63, 64, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 28, 16, 78, 83, 76, 39], ⟨236, true, (61961/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 46, 23, 18, 84, 77, 40], ⟨237, true, (199673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [54, 37, 23, 77, 53, 9], ⟨269, false, (44519/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 67, 26, 5, 55], ⟨127, false, (100691/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 68, 27, 6, 15, 69, 67], ⟨579, true, (122399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 6, 5, 80, 81, 75, 41], ⟨368, true, (32587/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [57, 37, 43, 81, 58, 12], ⟨146, false, (445667/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [58, 38, 44, 82, 57, 53, 70], ⟨156, false, (545907/1000000)⟩⟩]
def state61 : List Endpoint := [⟨156, false, (545907/1000000)⟩, ⟨146, false, (445667/1000000)⟩, ⟨368, true, (32587/250000)⟩, ⟨579, true, (122399/1000000)⟩, ⟨127, false, (100691/250000)⟩, ⟨269, false, (44519/100000)⟩, ⟨237, true, (199673/1000000)⟩, ⟨236, true, (61961/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [5, 66, 81, 8, 52, 57], ⟨278, false, (73183/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 67, 82, 9, 47, 52, 74], ⟨457, true, (30501/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [7, 68, 83, 10, 85, 24], ⟨467, false, (125313/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 69, 84, 11, 83, 39], ⟨789, true, (22501/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 71, 39, 12, 3], ⟨268, false, (22401/62500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 72, 40, 13, 51, 3, 79], ⟨456, true, (35721/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [55, 15, 83, 48, 97, 54, 56], ⟨26, true, (71581/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [56, 16, 84, 49, 20, 34, 47], ⟨16, true, (43201/200000)⟩⟩]
def state62 : List Endpoint := [⟨16, true, (43201/200000)⟩, ⟨26, true, (71581/500000)⟩, ⟨456, true, (35721/250000)⟩, ⟨268, false, (22401/62500)⟩, ⟨789, true, (22501/125000)⟩, ⟨467, false, (125313/500000)⟩, ⟨457, true, (30501/200000)⟩, ⟨278, false, (73183/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [57, 17, 85, 50, 57], ⟨346, false, (21917/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 79, 18, 81, 57, 99, 2], ⟨27, true, (38139/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 80, 19, 82, 37, 2], ⟨17, true, (51/400)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 81, 20, 83, 23, 2], ⟨347, false, (57557/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 82, 21, 84, 91, 49], ⟨137, true, (3597/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [14, 83, 22, 85, 68, 35], ⟨479, false, (367123/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 84, 25, 46, 103, 27, 52], ⟨37, true, (123771/500000)⟩⟩, ⟨.polynomial 62, [8, 103, 98], ⟨24, true, (164581/500000)⟩⟩]
def state63 : List Endpoint := [⟨24, true, (164581/500000)⟩, ⟨37, true, (123771/500000)⟩, ⟨479, false, (367123/1000000)⟩, ⟨137, true, (3597/20000)⟩, ⟨347, false, (57557/100000)⟩, ⟨17, true, (51/400)⟩, ⟨27, true, (38139/250000)⟩, ⟨346, false, (21917/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 94, [50, 5, 88], ⟨14, true, (99071/250000)⟩⟩, ⟨.polynomial 63, [104, 6, 49], ⟨15, true, (20481/62500)⟩⟩, ⟨.polynomial 65, [24, 99, 93], ⟨239, true, (385673/1000000)⟩⟩, ⟨.polynomial 66, [102, 101, 13], ⟨245, true, (82221/250000)⟩⟩, ⟨.polynomial 108, [30, 51, 92], ⟨124, true, (175287/250000)⟩⟩, ⟨.polynomial 106, [31, 102, 49], ⟨249, true, (21921/31250)⟩⟩, ⟨.polynomial 87, [55, 103, 25], ⟨259, true, (92589/250000)⟩⟩, ⟨.polynomial 67, [31, 104, 89], ⟨269, true, (20003/62500)⟩⟩]
def state64 : List Endpoint := [⟨269, true, (20003/62500)⟩, ⟨259, true, (92589/250000)⟩, ⟨249, true, (21921/31250)⟩, ⟨124, true, (175287/250000)⟩, ⟨245, true, (82221/250000)⟩, ⟨239, true, (385673/1000000)⟩, ⟨15, true, (20481/62500)⟩, ⟨14, true, (99071/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 102, [32, 59, 91], ⟨278, true, (43739/125000)⟩⟩, ⟨.polynomial 95, [62, 27, 94], ⟨138, true, (391211/1000000)⟩⟩, ⟨.polynomial 69, [103, 28, 93], ⟨378, true, (79087/250000)⟩⟩, ⟨.polynomial 70, [29, 103, 63], ⟨389, true, (391047/1000000)⟩⟩, ⟨.polynomial 71, [100, 37, 98], ⟨146, true, (80113/250000)⟩⟩, ⟨.polynomial 103, [13, 49, 119, 9, 89], ⟨25, true, (218751/1000000)⟩⟩, ⟨.polynomial 75, [114, 8, 11, 71, 87], ⟨234, true, (32649/250000)⟩⟩, ⟨.polynomial 76, [15, 104, 57, 11, 90], ⟨45, true, (5689/25000)⟩⟩]
def state65 : List Endpoint := [⟨45, true, (5689/25000)⟩, ⟨234, true, (32649/250000)⟩, ⟨25, true, (218751/1000000)⟩, ⟨146, true, (80113/250000)⟩, ⟨389, true, (391047/1000000)⟩, ⟨378, true, (79087/250000)⟩, ⟨138, true, (391211/1000000)⟩, ⟨278, true, (43739/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨45, true, (5689/25000)⟩, ⟨234, true, (32649/250000)⟩, ⟨25, true, (218751/1000000)⟩, ⟨146, true, (80113/250000)⟩, ⟨389, true, (391047/1000000)⟩, ⟨378, true, (79087/250000)⟩, ⟨138, true, (391211/1000000)⟩, ⟨278, true, (43739/125000)⟩, ⟨269, true, (20003/62500)⟩, ⟨259, true, (92589/250000)⟩, ⟨249, true, (21921/31250)⟩, ⟨124, true, (175287/250000)⟩, ⟨245, true, (82221/250000)⟩, ⟨239, true, (385673/1000000)⟩, ⟨15, true, (20481/62500)⟩, ⟨14, true, (99071/250000)⟩, ⟨24, true, (164581/500000)⟩, ⟨37, true, (123771/500000)⟩, ⟨479, false, (367123/1000000)⟩, ⟨137, true, (3597/20000)⟩, ⟨347, false, (57557/100000)⟩, ⟨27, true, (38139/250000)⟩, ⟨16, true, (43201/200000)⟩, ⟨26, true, (71581/500000)⟩, ⟨456, true, (35721/250000)⟩, ⟨268, false, (22401/62500)⟩, ⟨789, true, (22501/125000)⟩, ⟨467, false, (125313/500000)⟩, ⟨457, true, (30501/200000)⟩, ⟨146, false, (445667/1000000)⟩, ⟨579, true, (122399/1000000)⟩, ⟨127, false, (100691/250000)⟩, ⟨269, false, (44519/100000)⟩, ⟨236, true, (61961/500000)⟩, ⟨247, true, (380731/1000000)⟩, ⟨567, true, (29593/250000)⟩, ⟨134, false, (431129/500000)⟩, ⟨13, true, (65281/200000)⟩, ⟨149, true, (42839/250000)⟩, ⟨169, true, (152031/500000)⟩, ⟨148, true, (353257/1000000)⟩, ⟨349, true, (247537/500000)⟩, ⟨247, false, (277877/500000)⟩, ⟨469, false, (463849/1000000)⟩, ⟨126, false, (463393/1000000)⟩, ⟨69, true, (337681/1000000)⟩, ⟨479, true, (227741/1000000)⟩, ⟨126, true, (287389/1000000)⟩, ⟨127, true, (227417/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 33, 35, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 50, 53, 54, 55, 56, 60, 61, 63, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 9, [1, 3, 78, 74, 55], ⟨346, true, (121383/1000000)⟩⟩, ⟨.polynomial 10, [2, 41, 12, 74, 37], ⟨248, true, (64563/500000)⟩⟩, ⟨.polynomial 88, [14, 40, 13, 70, 56], ⟨145, true, (34673/250000)⟩⟩, ⟨.polynomial 107, [18, 68, 25, 70, 32], ⟨17, true, (12777/100000)⟩⟩, ⟨.polynomial 96, [82, 43, 12, 7, 48], ⟨469, true, (282347/1000000)⟩⟩, ⟨.polynomial 104, [39, 68, 12, 72, 36], ⟨478, true, (42177/250000)⟩⟩, ⟨.polynomial 89, [73, 67, 52, 71, 33], ⟨179, true, (119017/1000000)⟩⟩, ⟨.polynomial 90, [86, 52, 11, 30, 20, 88, 59], ⟨36, true, (70311/500000)⟩⟩]
def state66 : List Endpoint := [⟨36, true, (70311/500000)⟩, ⟨179, true, (119017/1000000)⟩, ⟨478, true, (42177/250000)⟩, ⟨469, true, (282347/1000000)⟩, ⟨17, true, (12777/100000)⟩, ⟨145, true, (34673/250000)⟩, ⟨248, true, (64563/500000)⟩, ⟨346, true, (121383/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 78, [73, 9, 80, 19, 27, 86, 50], ⟨136, true, (529/3125)⟩⟩, ⟨.polynomial 79, [71, 19, 35, 87, 70, 7, 51], ⟨689, true, (33823/200000)⟩⟩, ⟨.polynomial 98, [50, 43, 16, 88, 83, 57, 46], ⟨268, true, (3099/25000)⟩⟩, ⟨.polynomial 80, [11, 30, 39, 48, 93, 85, 62], ⟨47, true, (88561/500000)⟩⟩, ⟨.polynomial 105, [14, 58, 94, 22, 33, 80, 71], ⟨257, true, (31311/200000)⟩⟩, ⟨.polynomial 81, [97, 59, 95, 54, 30, 81, 72], ⟨357, true, (57883/250000)⟩⟩, ⟨.polynomial 91, [26, 7, 82, 62, 23, 81, 68], ⟨157, true, (27021/250000)⟩⟩, ⟨.polynomial 35, [93, 8, 23, 82, 25, 80, 58], ⟨127, true, (228673/1000000)⟩⟩]
def state67 : List Endpoint := [⟨127, true, (228673/1000000)⟩, ⟨157, true, (27021/250000)⟩, ⟨357, true, (57883/250000)⟩, ⟨257, true, (31311/200000)⟩, ⟨47, true, (88561/500000)⟩, ⟨268, true, (3099/25000)⟩, ⟨689, true, (33823/200000)⟩, ⟨136, true, (529/3125)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 36, [100, 81, 30, 88, 53, 51, 67], ⟨67, true, (135727/1000000)⟩⟩, ⟨.polynomial 99, [33, 10, 32, 93, 102, 63, 72], ⟨79, true, (110907/1000000)⟩⟩, ⟨.polynomial 39, [29, 79, 21, 94, 96, 11, 36], ⟨126, true, (144471/500000)⟩⟩, ⟨.polynomial 39, [30, 80, 22, 95, 97, 12, 63], ⟨479, true, (114457/500000)⟩⟩, ⟨.polynomial 41, [8, 16, 87], ⟨14, true, (99473/250000)⟩⟩, ⟨.polynomial 42, [9, 3, 1], ⟨49, true, (516943/1000000)⟩⟩, ⟨.polynomial 92, [104, 18, 7], ⟨15, true, (164427/500000)⟩⟩, ⟨.polynomial 44, [6, 104, 85], ⟨78, true, (321727/1000000)⟩⟩]
def state68 : List Endpoint := [⟨78, true, (321727/1000000)⟩, ⟨15, true, (164427/500000)⟩, ⟨49, true, (516943/1000000)⟩, ⟨14, true, (99473/250000)⟩, ⟨479, true, (114457/500000)⟩, ⟨126, true, (144471/500000)⟩, ⟨79, true, (110907/1000000)⟩, ⟨67, true, (135727/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨78, true, (321727/1000000)⟩, ⟨15, true, (164427/500000)⟩, ⟨49, true, (516943/1000000)⟩, ⟨14, true, (99473/250000)⟩, ⟨479, true, (114457/500000)⟩, ⟨126, true, (144471/500000)⟩, ⟨79, true, (110907/1000000)⟩, ⟨67, true, (135727/1000000)⟩, ⟨127, true, (228673/1000000)⟩, ⟨157, true, (27021/250000)⟩, ⟨357, true, (57883/250000)⟩, ⟨257, true, (31311/200000)⟩, ⟨47, true, (88561/500000)⟩, ⟨268, true, (3099/25000)⟩, ⟨689, true, (33823/200000)⟩, ⟨136, true, (529/3125)⟩, ⟨36, true, (70311/500000)⟩, ⟨179, true, (119017/1000000)⟩, ⟨478, true, (42177/250000)⟩, ⟨469, true, (282347/1000000)⟩, ⟨17, true, (12777/100000)⟩, ⟨145, true, (34673/250000)⟩, ⟨248, true, (64563/500000)⟩, ⟨346, true, (121383/1000000)⟩, ⟨146, true, (80113/250000)⟩, ⟨378, true, (79087/250000)⟩, ⟨269, true, (20003/62500)⟩, ⟨245, true, (82221/250000)⟩, ⟨239, true, (385673/1000000)⟩, ⟨24, true, (164581/500000)⟩, ⟨347, false, (57557/100000)⟩, ⟨27, true, (38139/250000)⟩, ⟨26, true, (71581/500000)⟩, ⟨456, true, (35721/250000)⟩, ⟨268, false, (22401/62500)⟩, ⟨789, true, (22501/125000)⟩, ⟨457, true, (30501/200000)⟩, ⟨146, false, (445667/1000000)⟩, ⟨579, true, (122399/1000000)⟩, ⟨269, false, (44519/100000)⟩, ⟨247, true, (380731/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 29, 32, 36, 37, 40, 44, 45, 47, 48, 49, 50, 52, 53, 54, 56, 58, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 45, [7, 6, 53], ⟨69, true, (169817/500000)⟩⟩, ⟨.polynomial 48, [48, 71, 25], ⟨126, false, (463043/1000000)⟩⟩, ⟨.polynomial 50, [72, 48, 28], ⟨469, false, (463447/1000000)⟩⟩, ⟨.polynomial 84, [49, 71, 7], ⟨247, false, (554581/1000000)⟩⟩, ⟨.polynomial 84, [44, 72, 8], ⟨249, true, (140529/200000)⟩⟩, ⟨.polynomial 100, [16, 13, 14], ⟨125, true, (7708/15625)⟩⟩, ⟨.polynomial 51, [17, 74, 44], ⟨259, true, (185977/500000)⟩⟩, ⟨.polynomial 101, [30, 70, 26], ⟨349, true, (49673/100000)⟩⟩]
def state69 : List Endpoint := [⟨349, true, (49673/100000)⟩, ⟨259, true, (185977/500000)⟩, ⟨125, true, (7708/15625)⟩, ⟨249, true, (140529/200000)⟩, ⟨247, false, (554581/1000000)⟩, ⟨469, false, (463447/1000000)⟩, ⟨126, false, (463043/1000000)⟩, ⟨69, true, (169817/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 56, [67, 26, 63], ⟨148, true, (88677/250000)⟩⟩, ⟨.polynomial 93, [66, 26, 62], ⟨169, true, (305017/1000000)⟩⟩, ⟨.polynomial 58, [0, 49], ⟨129, true, (172279/1000000)⟩⟩, ⟨.polynomial 59, [1, 48], ⟨149, true, (172137/1000000)⟩⟩, ⟨.polynomial 60, [13], ⟨13, true, (164427/500000)⟩⟩, ⟨.polynomial 61, [34], ⟨134, false, (215327/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [66, 37, 89, 30, 88, 24, 50], ⟨567, true, (118717/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [65, 24, 35, 89, 90, 48, 39], ⟨467, true, (134707/1000000)⟩⟩]
def state70 : List Endpoint := [⟨467, true, (134707/1000000)⟩, ⟨567, true, (118717/1000000)⟩, ⟨134, false, (215327/250000)⟩, ⟨13, true, (164427/500000)⟩, ⟨149, true, (172137/1000000)⟩, ⟨129, true, (172279/1000000)⟩, ⟨169, true, (305017/1000000)⟩, ⟨148, true, (88677/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [65, 54, 22, 90, 45, 43, 11], ⟨247, true, (190801/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [66, 55, 23, 91, 49, 86, 43], ⟨267, true, (16787/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [66, 32, 17, 91, 96, 89, 46], ⟨236, true, (124053/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [67, 54, 25, 19, 97, 90, 47], ⟨237, true, (50107/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [67, 44, 25, 90, 66, 9], ⟨269, false, (444763/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 80, 29, 4, 68], ⟨127, false, (401893/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 81, 30, 5, 15, 82, 80], ⟨579, true, (61299/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 7, 5, 93, 94, 88, 48], ⟨368, true, (65227/500000)⟩⟩]
def state71 : List Endpoint := [⟨368, true, (65227/500000)⟩, ⟨579, true, (61299/500000)⟩, ⟨127, false, (401893/1000000)⟩, ⟨269, false, (444763/1000000)⟩, ⟨237, true, (50107/250000)⟩, ⟨236, true, (124053/1000000)⟩, ⟨267, true, (16787/125000)⟩, ⟨247, true, (190801/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [70, 43, 50, 94, 71, 12], ⟨146, false, (222591/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [71, 44, 51, 95, 70, 66, 83], ⟨156, false, (545663/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [5, 79, 94, 8, 60, 70], ⟨278, false, (584889/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 80, 95, 9, 54, 60, 87], ⟨457, true, (76377/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [7, 81, 96, 10, 98, 25], ⟨467, false, (62547/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [8, 82, 97, 11, 96, 43], ⟨789, true, (180477/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 84, 43, 12, 3], ⟨268, false, (357593/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 85, 44, 13, 58, 3, 92], ⟨456, true, (14317/100000)⟩⟩]
def state72 : List Endpoint := [⟨456, true, (14317/100000)⟩, ⟨268, false, (357593/1000000)⟩, ⟨789, true, (180477/1000000)⟩, ⟨467, false, (62547/250000)⟩, ⟨457, true, (76377/500000)⟩, ⟨278, false, (584889/1000000)⟩, ⟨156, false, (545663/1000000)⟩, ⟨146, false, (222591/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [62, 16, 96, 55, 110, 61, 63], ⟨26, true, (71859/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [63, 17, 97, 56, 20, 36, 53], ⟨16, true, (218477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [64, 18, 98, 57, 64], ⟨346, false, (347863/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 92, 19, 94, 64, 112, 2], ⟨27, true, (15293/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 93, 20, 95, 39, 2], ⟨17, true, (128761/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 94, 21, 96, 23, 2], ⟨347, false, (287059/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 95, 22, 97, 104, 53], ⟨137, true, (90171/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [14, 96, 23, 98, 81, 36], ⟨479, false, (366933/1000000)⟩⟩]
def state73 : List Endpoint := [⟨479, false, (366933/1000000)⟩, ⟨137, true, (90171/500000)⟩, ⟨347, false, (287059/500000)⟩, ⟨17, true, (128761/1000000)⟩, ⟨27, true, (15293/100000)⟩, ⟨346, false, (347863/1000000)⟩, ⟨16, true, (218477/1000000)⟩, ⟨26, true, (71859/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨479, false, (366933/1000000)⟩, ⟨137, true, (90171/500000)⟩, ⟨347, false, (287059/500000)⟩, ⟨17, true, (128761/1000000)⟩, ⟨27, true, (15293/100000)⟩, ⟨16, true, (218477/1000000)⟩, ⟨26, true, (71859/500000)⟩, ⟨456, true, (14317/100000)⟩, ⟨268, false, (357593/1000000)⟩, ⟨789, true, (180477/1000000)⟩, ⟨467, false, (62547/250000)⟩, ⟨457, true, (76377/500000)⟩, ⟨156, false, (545663/1000000)⟩, ⟨146, false, (222591/500000)⟩, ⟨368, true, (65227/500000)⟩, ⟨579, true, (61299/500000)⟩, ⟨127, false, (401893/1000000)⟩, ⟨269, false, (444763/1000000)⟩, ⟨237, true, (50107/250000)⟩, ⟨236, true, (124053/1000000)⟩, ⟨267, true, (16787/125000)⟩, ⟨247, true, (190801/500000)⟩, ⟨467, true, (134707/1000000)⟩, ⟨567, true, (118717/1000000)⟩, ⟨134, false, (215327/250000)⟩, ⟨13, true, (164427/500000)⟩, ⟨149, true, (172137/1000000)⟩, ⟨169, true, (305017/1000000)⟩, ⟨148, true, (88677/250000)⟩, ⟨349, true, (49673/100000)⟩, ⟨125, true, (7708/15625)⟩, ⟨247, false, (554581/1000000)⟩, ⟨469, false, (463447/1000000)⟩, ⟨126, false, (463043/1000000)⟩, ⟨69, true, (169817/500000)⟩, ⟨49, true, (516943/1000000)⟩, ⟨479, true, (114457/500000)⟩, ⟨126, true, (144471/500000)⟩, ⟨127, true, (228673/1000000)⟩, ⟨157, true, (27021/250000)⟩, ⟨257, true, (31311/200000)⟩, ⟨47, true, (88561/500000)⟩, ⟨268, true, (3099/25000)⟩, ⟨689, true, (33823/200000)⟩, ⟨136, true, (529/3125)⟩, ⟨36, true, (70311/500000)⟩, ⟨248, true, (64563/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 34, 36, 37, 38, 39, 42, 44, 45, 48, 49, 51, 52, 53, 54, 55, 56, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 63, 23, 39, 82, 25, 45], ⟨37, true, (124483/500000)⟩⟩, ⟨.polynomial 62, [7, 82, 77], ⟨24, true, (164859/500000)⟩⟩, ⟨.polynomial 94, [43, 5, 67], ⟨14, true, (398883/1000000)⟩⟩, ⟨.polynomial 63, [83, 6, 42], ⟨15, true, (65969/200000)⟩⟩, ⟨.polynomial 65, [22, 78, 72], ⟨239, true, (96607/250000)⟩⟩, ⟨.polynomial 66, [81, 80, 12], ⟨245, true, (32917/100000)⟩⟩, ⟨.polynomial 108, [27, 44, 71], ⟨124, true, (28131/40000)⟩⟩, ⟨.polynomial 106, [28, 81, 43], ⟨249, true, (175879/250000)⟩⟩]
def state74 : List Endpoint := [⟨249, true, (175879/250000)⟩, ⟨124, true, (28131/40000)⟩, ⟨245, true, (32917/100000)⟩, ⟨239, true, (96607/250000)⟩, ⟨15, true, (65969/200000)⟩, ⟨14, true, (398883/1000000)⟩, ⟨24, true, (164859/500000)⟩, ⟨37, true, (124483/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 87, [48, 82, 23], ⟨259, true, (372153/1000000)⟩⟩, ⟨.polynomial 67, [29, 83, 68], ⟨269, true, (40037/125000)⟩⟩, ⟨.polynomial 102, [30, 52, 70], ⟨278, true, (43907/125000)⟩⟩, ⟨.polynomial 95, [55, 25, 73], ⟨138, true, (196367/500000)⟩⟩, ⟨.polynomial 69, [82, 26, 72], ⟨378, true, (158227/500000)⟩⟩, ⟨.polynomial 70, [27, 82, 56], ⟨389, true, (392569/1000000)⟩⟩, ⟨.polynomial 71, [79, 36, 77], ⟨146, true, (320707/1000000)⟩⟩, ⟨.polynomial 103, [13, 45, 98, 9, 68], ⟨25, true, (220499/1000000)⟩⟩]
def state75 : List Endpoint := [⟨25, true, (220499/1000000)⟩, ⟨146, true, (320707/1000000)⟩, ⟨389, true, (392569/1000000)⟩, ⟨378, true, (158227/500000)⟩, ⟨138, true, (196367/500000)⟩, ⟨278, true, (43907/125000)⟩, ⟨269, true, (40037/125000)⟩, ⟨259, true, (372153/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 75, [93, 8, 11, 62, 66], ⟨234, true, (5263/40000)⟩⟩, ⟨.polynomial 76, [15, 83, 52, 11, 69], ⟨45, true, (57281/250000)⟩⟩, ⟨.polynomial 9, [1, 3, 94, 90, 71], ⟨346, true, (121779/1000000)⟩⟩, ⟨.polynomial 10, [2, 47, 12, 90, 43], ⟨248, true, (65061/500000)⟩⟩, ⟨.polynomial 88, [14, 46, 13, 86, 72], ⟨145, true, (139267/1000000)⟩⟩, ⟨.polynomial 107, [18, 84, 26, 86, 34], ⟨17, true, (16121/125000)⟩⟩, ⟨.polynomial 96, [98, 49, 12, 7, 55], ⟨469, true, (2831/10000)⟩⟩, ⟨.polynomial 104, [44, 84, 12, 88, 39], ⟨478, true, (84793/500000)⟩⟩]
def state76 : List Endpoint := [⟨478, true, (84793/500000)⟩, ⟨469, true, (2831/10000)⟩, ⟨17, true, (16121/125000)⟩, ⟨145, true, (139267/1000000)⟩, ⟨248, true, (65061/500000)⟩, ⟨346, true, (121779/1000000)⟩, ⟨45, true, (57281/250000)⟩, ⟨234, true, (5263/40000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 89, [89, 83, 60, 87, 34], ⟨179, true, (59831/500000)⟩⟩, ⟨.polynomial 90, [102, 59, 11, 31, 20, 104, 75], ⟨36, true, (141407/1000000)⟩⟩, ⟨.polynomial 78, [89, 9, 96, 19, 27, 102, 57], ⟨136, true, (170241/1000000)⟩⟩, ⟨.polynomial 79, [87, 19, 36, 103, 86, 7, 58], ⟨689, true, (170061/1000000)⟩⟩, ⟨.polynomial 98, [56, 47, 16, 104, 99, 65, 52], ⟨268, true, (31173/250000)⟩⟩, ⟨.polynomial 80, [11, 30, 40, 54, 109, 101, 78], ⟨47, true, (178091/1000000)⟩⟩, ⟨.polynomial 105, [14, 66, 110, 22, 34, 96, 87], ⟨257, true, (157623/1000000)⟩⟩, ⟨.polynomial 81, [113, 67, 111, 60, 30, 97, 88], ⟨357, true, (232641/1000000)⟩⟩]
def state77 : List Endpoint := [⟨357, true, (232641/1000000)⟩, ⟨257, true, (157623/1000000)⟩, ⟨47, true, (178091/1000000)⟩, ⟨268, true, (31173/250000)⟩, ⟨689, true, (170061/1000000)⟩, ⟨136, true, (170241/1000000)⟩, ⟨36, true, (141407/1000000)⟩, ⟨179, true, (59831/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨357, true, (232641/1000000)⟩, ⟨257, true, (157623/1000000)⟩, ⟨47, true, (178091/1000000)⟩, ⟨268, true, (31173/250000)⟩, ⟨689, true, (170061/1000000)⟩, ⟨136, true, (170241/1000000)⟩, ⟨36, true, (141407/1000000)⟩, ⟨179, true, (59831/500000)⟩, ⟨478, true, (84793/500000)⟩, ⟨469, true, (2831/10000)⟩, ⟨17, true, (16121/125000)⟩, ⟨145, true, (139267/1000000)⟩, ⟨248, true, (65061/500000)⟩, ⟨346, true, (121779/1000000)⟩, ⟨146, true, (320707/1000000)⟩, ⟨378, true, (158227/500000)⟩, ⟨269, true, (40037/125000)⟩, ⟨259, true, (372153/1000000)⟩, ⟨249, true, (175879/250000)⟩, ⟨124, true, (28131/40000)⟩, ⟨245, true, (32917/100000)⟩, ⟨239, true, (96607/250000)⟩, ⟨15, true, (65969/200000)⟩, ⟨14, true, (398883/1000000)⟩, ⟨24, true, (164859/500000)⟩, ⟨479, false, (366933/1000000)⟩, ⟨347, false, (287059/500000)⟩, ⟨27, true, (15293/100000)⟩, ⟨26, true, (71859/500000)⟩, ⟨456, true, (14317/100000)⟩, ⟨268, false, (357593/1000000)⟩, ⟨789, true, (180477/1000000)⟩, ⟨457, true, (76377/500000)⟩, ⟨146, false, (222591/500000)⟩, ⟨579, true, (61299/500000)⟩, ⟨269, false, (444763/1000000)⟩, ⟨247, true, (190801/500000)⟩, ⟨567, true, (118717/1000000)⟩, ⟨13, true, (164427/500000)⟩, ⟨469, false, (463447/1000000)⟩, ⟨126, false, (463043/1000000)⟩, ⟨479, true, (114457/500000)⟩, ⟨127, true, (228673/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 38, 39, 40, 41, 43, 45, 47, 49, 53, 55, 57, 64, 65, 68, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 91, [20, 7, 62, 42, 17, 61, 48], ⟨157, true, (108689/1000000)⟩⟩, ⟨.polynomial 35, [73, 8, 17, 62, 19, 60, 40], ⟨127, true, (229461/1000000)⟩⟩, ⟨.polynomial 36, [80, 61, 24, 68, 40, 39, 47], ⟨67, true, (27283/200000)⟩⟩, ⟨.polynomial 99, [27, 10, 26, 73, 82, 44, 52], ⟨79, true, (55813/500000)⟩⟩, ⟨.polynomial 39, [23, 59, 18, 74, 76, 11, 29], ⟨126, true, (289859/1000000)⟩⟩, ⟨.polynomial 39, [24, 60, 19, 75, 77, 12, 45], ⟨479, true, (45939/200000)⟩⟩, ⟨.polynomial 41, [8, 16, 67], ⟨14, true, (400059/1000000)⟩⟩, ⟨.polynomial 42, [9, 3, 1], ⟨49, true, (129853/250000)⟩⟩]
def state78 : List Endpoint := [⟨49, true, (129853/250000)⟩, ⟨14, true, (400059/1000000)⟩, ⟨479, true, (45939/200000)⟩, ⟨126, true, (289859/1000000)⟩, ⟨79, true, (55813/500000)⟩, ⟨67, true, (27283/200000)⟩, ⟨127, true, (229461/1000000)⟩, ⟨157, true, (108689/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 92, [84, 18, 7], ⟨15, true, (330657/1000000)⟩⟩, ⟨.polynomial 44, [6, 84, 65], ⟨78, true, (64483/200000)⟩⟩, ⟨.polynomial 45, [7, 6, 65], ⟨69, true, (341041/1000000)⟩⟩, ⟨.polynomial 48, [60, 83, 25], ⟨126, false, (115697/250000)⟩⟩, ⟨.polynomial 50, [84, 60, 28], ⟨469, false, (463199/1000000)⟩⟩, ⟨.polynomial 84, [61, 83, 7], ⟨247, false, (2769/5000)⟩⟩, ⟨.polynomial 84, [50, 84, 8], ⟨249, true, (704297/1000000)⟩⟩, ⟨.polynomial 100, [16, 13, 14], ⟨125, true, (495773/1000000)⟩⟩]
def state79 : List Endpoint := [⟨125, true, (495773/1000000)⟩, ⟨249, true, (704297/1000000)⟩, ⟨247, false, (2769/5000)⟩, ⟨469, false, (463199/1000000)⟩, ⟨126, false, (115697/250000)⟩, ⟨69, true, (341041/1000000)⟩, ⟨78, true, (64483/200000)⟩, ⟨15, true, (330657/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 51, [17, 86, 50], ⟨259, true, (373221/1000000)⟩⟩, ⟨.polynomial 101, [30, 82, 26], ⟨349, true, (497879/1000000)⟩⟩, ⟨.polynomial 56, [79, 26, 75], ⟨148, true, (177793/500000)⟩⟩, ⟨.polynomial 93, [78, 26, 74], ⟨169, true, (152831/500000)⟩⟩, ⟨.polynomial 58, [0, 55], ⟨129, true, (172771/1000000)⟩⟩, ⟨.polynomial 59, [1, 54], ⟨149, true, (86323/500000)⟩⟩, ⟨.polynomial 60, [13], ⟨13, true, (330657/1000000)⟩⟩, ⟨.polynomial 61, [34], ⟨134, false, (860733/1000000)⟩⟩]
def state80 : List Endpoint := [⟨134, false, (860733/1000000)⟩, ⟨13, true, (330657/1000000)⟩, ⟨149, true, (86323/500000)⟩, ⟨129, true, (172771/1000000)⟩, ⟨169, true, (152831/500000)⟩, ⟨148, true, (177793/500000)⟩, ⟨349, true, (497879/1000000)⟩, ⟨259, true, (373221/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [78, 37, 101, 30, 100, 24, 56], ⟨567, true, (118941/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [77, 24, 35, 101, 102, 54, 39], ⟨467, true, (13489/100000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [77, 60, 22, 102, 50, 46, 11], ⟨247, true, (382131/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [78, 61, 23, 103, 55, 98, 43], ⟨267, true, (134449/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [78, 32, 17, 103, 108, 101, 49], ⟨236, true, (62067/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [79, 60, 25, 19, 109, 102, 50], ⟨237, true, (25117/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [79, 44, 25, 102, 78, 9], ⟨269, false, (55557/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [80, 92, 29, 4, 14, 93, 91], ⟨579, true, (30683/250000)⟩⟩]
def state81 : List Endpoint := [⟨579, true, (30683/250000)⟩, ⟨269, false, (55557/125000)⟩, ⟨237, true, (25117/125000)⟩, ⟨236, true, (62067/500000)⟩, ⟨267, true, (134449/1000000)⟩, ⟨247, true, (382131/1000000)⟩, ⟨467, true, (13489/100000)⟩, ⟨567, true, (118941/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨579, true, (30683/250000)⟩, ⟨269, false, (55557/125000)⟩, ⟨237, true, (25117/125000)⟩, ⟨236, true, (62067/500000)⟩, ⟨267, true, (134449/1000000)⟩, ⟨247, true, (382131/1000000)⟩, ⟨467, true, (13489/100000)⟩, ⟨567, true, (118941/1000000)⟩, ⟨134, false, (860733/1000000)⟩, ⟨13, true, (330657/1000000)⟩, ⟨149, true, (86323/500000)⟩, ⟨169, true, (152831/500000)⟩, ⟨148, true, (177793/500000)⟩, ⟨349, true, (497879/1000000)⟩, ⟨125, true, (495773/1000000)⟩, ⟨247, false, (2769/5000)⟩, ⟨469, false, (463199/1000000)⟩, ⟨126, false, (115697/250000)⟩, ⟨69, true, (341041/1000000)⟩, ⟨49, true, (129853/250000)⟩, ⟨14, true, (400059/1000000)⟩, ⟨479, true, (45939/200000)⟩, ⟨126, true, (289859/1000000)⟩, ⟨127, true, (229461/1000000)⟩, ⟨157, true, (108689/1000000)⟩, ⟨257, true, (157623/1000000)⟩, ⟨47, true, (178091/1000000)⟩, ⟨268, true, (31173/250000)⟩, ⟨689, true, (170061/1000000)⟩, ⟨136, true, (170241/1000000)⟩, ⟨36, true, (141407/1000000)⟩, ⟨469, true, (2831/10000)⟩, ⟨17, true, (16121/125000)⟩, ⟨248, true, (65061/500000)⟩, ⟨346, true, (121779/1000000)⟩, ⟨378, true, (158227/500000)⟩, ⟨269, true, (40037/125000)⟩, ⟨245, true, (32917/100000)⟩, ⟨24, true, (164859/500000)⟩, ⟨347, false, (287059/500000)⟩, ⟨27, true, (15293/100000)⟩, ⟨456, true, (14317/100000)⟩, ⟨268, false, (357593/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (92793/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 47, 48, 52, 56, 58, 59, 61, 62, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [15, 6, 4, 72, 73, 67, 35], ⟨368, true, (32631/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [49, 32, 37, 73, 50, 11], ⟨146, false, (5561/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [50, 33, 38, 74, 49, 45, 62], ⟨156, false, (68189/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [4, 58, 73, 7, 45, 49], ⟨278, false, (146129/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [5, 59, 74, 8, 41, 45, 66], ⟨457, true, (30583/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [6, 60, 75, 9, 77, 21], ⟨467, false, (31237/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [7, 61, 76, 10, 75, 34], ⟨789, true, (113/625)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,8, true⟩, [3, 63, 34, 11, 3], ⟨268, false, (357067/1000000)⟩⟩]
def state82 : List Endpoint := [⟨268, false, (357067/1000000)⟩, ⟨789, true, (113/625)⟩, ⟨467, false, (31237/125000)⟩, ⟨457, true, (30583/200000)⟩, ⟨278, false, (146129/250000)⟩, ⟨156, false, (68189/125000)⟩, ⟨146, false, (5561/12500)⟩, ⟨368, true, (32631/250000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 64, 35, 12, 45, 3, 71], ⟨456, true, (143357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [48, 15, 75, 43, 89, 47, 49], ⟨26, true, (144057/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 16, 76, 44, 19, 30, 42], ⟨16, true, (55067/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [50, 17, 77, 45, 50], ⟨346, false, (86557/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 71, 18, 73, 50, 91, 2], ⟨27, true, (153157/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 72, 19, 74, 33, 2], ⟨17, true, (32419/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 73, 20, 75, 22, 2], ⟨347, false, (573247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 74, 21, 76, 83, 44], ⟨137, true, (36133/200000)⟩⟩]
def state83 : List Endpoint := [⟨137, true, (36133/200000)⟩, ⟨347, false, (573247/1000000)⟩, ⟨17, true, (32419/250000)⟩, ⟨27, true, (153157/1000000)⟩, ⟨346, false, (86557/250000)⟩, ⟨16, true, (55067/250000)⟩, ⟨26, true, (144057/1000000)⟩, ⟨456, true, (143357/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [14, 75, 22, 77, 60, 32], ⟨479, false, (11463/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [14, 76, 24, 41, 95, 26, 47], ⟨37, true, (249947/1000000)⟩⟩, ⟨.polynomial 62, [8, 95, 90], ⟨24, true, (330057/1000000)⟩⟩, ⟨.polynomial 94, [45, 5, 80], ⟨14, true, (400767/1000000)⟩⟩, ⟨.polynomial 63, [96, 6, 44], ⟨15, true, (66273/200000)⟩⟩, ⟨.polynomial 65, [23, 91, 85], ⟨239, true, (48367/125000)⟩⟩, ⟨.polynomial 66, [94, 93, 13], ⟨245, true, (329357/1000000)⟩⟩, ⟨.polynomial 108, [28, 46, 84], ⟨124, true, (44037/62500)⟩⟩]
def state84 : List Endpoint := [⟨124, true, (44037/62500)⟩, ⟨245, true, (329357/1000000)⟩, ⟨239, true, (48367/125000)⟩, ⟨15, true, (66273/200000)⟩, ⟨14, true, (400767/1000000)⟩, ⟨24, true, (330057/1000000)⟩, ⟨37, true, (249947/1000000)⟩, ⟨479, false, (11463/31250)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 106, [29, 94, 45], ⟨249, true, (352413/500000)⟩⟩, ⟨.polynomial 87, [50, 95, 25], ⟨259, true, (74671/200000)⟩⟩, ⟨.polynomial 67, [30, 96, 81], ⟨269, true, (320449/1000000)⟩⟩, ⟨.polynomial 95, [56, 26, 85], ⟨138, true, (78753/200000)⟩⟩, ⟨.polynomial 70, [27, 93, 56], ⟨389, true, (78717/200000)⟩⟩, ⟨.polynomial 71, [90, 35, 88], ⟨146, true, (32089/100000)⟩⟩, ⟨.polynomial 103, [11, 44, 109, 7, 79], ⟨25, true, (221637/1000000)⟩⟩, ⟨.polynomial 75, [104, 6, 9, 64, 77], ⟨234, true, (33057/250000)⟩⟩]
def state85 : List Endpoint := [⟨234, true, (33057/250000)⟩, ⟨25, true, (221637/1000000)⟩, ⟨146, true, (32089/100000)⟩, ⟨389, true, (78717/200000)⟩, ⟨138, true, (78753/200000)⟩, ⟨269, true, (320449/1000000)⟩, ⟨259, true, (74671/200000)⟩, ⟨249, true, (352413/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨234, true, (33057/250000)⟩, ⟨25, true, (221637/1000000)⟩, ⟨146, true, (32089/100000)⟩, ⟨389, true, (78717/200000)⟩, ⟨138, true, (78753/200000)⟩, ⟨269, true, (320449/1000000)⟩, ⟨259, true, (74671/200000)⟩, ⟨249, true, (352413/500000)⟩, ⟨124, true, (44037/62500)⟩, ⟨245, true, (329357/1000000)⟩, ⟨239, true, (48367/125000)⟩, ⟨15, true, (66273/200000)⟩, ⟨14, true, (400767/1000000)⟩, ⟨24, true, (330057/1000000)⟩, ⟨37, true, (249947/1000000)⟩, ⟨479, false, (11463/31250)⟩, ⟨137, true, (36133/200000)⟩, ⟨347, false, (573247/1000000)⟩, ⟨27, true, (153157/1000000)⟩, ⟨16, true, (55067/250000)⟩, ⟨26, true, (144057/1000000)⟩, ⟨456, true, (143357/1000000)⟩, ⟨268, false, (357067/1000000)⟩, ⟨789, true, (113/625)⟩, ⟨467, false, (31237/125000)⟩, ⟨457, true, (30583/200000)⟩, ⟨146, false, (5561/12500)⟩, ⟨579, true, (30683/250000)⟩, ⟨269, false, (55557/125000)⟩, ⟨236, true, (62067/500000)⟩, ⟨247, true, (382131/1000000)⟩, ⟨567, true, (118941/1000000)⟩, ⟨134, false, (860733/1000000)⟩, ⟨13, true, (330657/1000000)⟩, ⟨149, true, (86323/500000)⟩, ⟨169, true, (152831/500000)⟩, ⟨148, true, (177793/500000)⟩, ⟨349, true, (497879/1000000)⟩, ⟨247, false, (2769/5000)⟩, ⟨469, false, (463199/1000000)⟩, ⟨126, false, (115697/250000)⟩, ⟨69, true, (341041/1000000)⟩, ⟨49, true, (129853/250000)⟩, ⟨479, true, (45939/200000)⟩, ⟨126, true, (289859/1000000)⟩, ⟨127, true, (229461/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 30, 32, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 53, 54, 55, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.polynomial 76, [13, 62, 42, 9, 48], ⟨45, true, (115099/500000)⟩⟩, ⟨.polynomial 9, [1, 3, 72, 68, 50], ⟨346, true, (61023/500000)⟩⟩, ⟨.polynomial 10, [2, 38, 10, 68, 34], ⟨248, true, (26151/200000)⟩⟩, ⟨.polynomial 88, [12, 37, 11, 65, 51], ⟨145, true, (69817/500000)⟩⟩, ⟨.polynomial 107, [16, 63, 23, 65, 30], ⟨17, true, (4057/31250)⟩⟩, ⟨.polynomial 96, [76, 40, 10, 7, 45], ⟨469, true, (141809/500000)⟩⟩, ⟨.polynomial 89, [67, 61, 49, 65, 30], ⟨179, true, (30023/250000)⟩⟩, ⟨.polynomial 90, [79, 48, 10, 27, 17, 81, 54], ⟨36, true, (141929/1000000)⟩⟩]
def state86 : List Endpoint := [⟨36, true, (141929/1000000)⟩, ⟨179, true, (30023/250000)⟩, ⟨469, true, (141809/500000)⟩, ⟨17, true, (4057/31250)⟩, ⟨145, true, (69817/500000)⟩, ⟨248, true, (26151/200000)⟩, ⟨346, true, (61023/500000)⟩, ⟨45, true, (115099/500000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 78, [67, 8, 73, 16, 24, 79, 46], ⟨136, true, (85433/500000)⟩⟩, ⟨.polynomial 98, [45, 38, 13, 80, 75, 53, 41], ⟨268, true, (62573/500000)⟩⟩, ⟨.polynomial 80, [9, 26, 35, 43, 85, 77, 56], ⟨47, true, (44693/250000)⟩⟩, ⟨.polynomial 105, [12, 54, 86, 18, 29, 73, 64], ⟨257, true, (158321/1000000)⟩⟩, ⟨.polynomial 81, [89, 55, 87, 49, 26, 74, 65], ⟨357, true, (58347/250000)⟩⟩, ⟨.polynomial 91, [22, 6, 75, 58, 19, 74, 61], ⟨157, true, (3409/31250)⟩⟩, ⟨.polynomial 35, [85, 7, 19, 75, 21, 73, 53], ⟨127, true, (57491/250000)⟩⟩, ⟨.polynomial 36, [92, 74, 26, 80, 48, 46, 61], ⟨67, true, (27381/200000)⟩⟩]
def state87 : List Endpoint := [⟨67, true, (27381/200000)⟩, ⟨127, true, (57491/250000)⟩, ⟨157, true, (3409/31250)⟩, ⟨357, true, (58347/250000)⟩, ⟨257, true, (158321/1000000)⟩, ⟨47, true, (44693/250000)⟩, ⟨268, true, (62573/500000)⟩, ⟨136, true, (85433/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 99, [29, 9, 28, 85, 94, 59, 65], ⟨79, true, (112117/1000000)⟩⟩, ⟨.polynomial 39, [25, 72, 19, 86, 88, 10, 32], ⟨126, true, (7261/25000)⟩⟩, ⟨.polynomial 39, [26, 73, 20, 87, 89, 11, 58], ⟨479, true, (230209/1000000)⟩⟩, ⟨.polynomial 41, [8, 14, 80], ⟨14, true, (100399/250000)⟩⟩, ⟨.polynomial 42, [9, 3, 1], ⟨49, true, (260549/500000)⟩⟩, ⟨.polynomial 92, [96, 16, 7], ⟨15, true, (41489/125000)⟩⟩, ⟨.polynomial 44, [6, 96, 78], ⟨78, true, (64581/200000)⟩⟩, ⟨.polynomial 48, [72, 94, 25], ⟨126, false, (92521/200000)⟩⟩]
def state88 : List Endpoint := [⟨126, false, (92521/200000)⟩, ⟨78, true, (64581/200000)⟩, ⟨15, true, (41489/125000)⟩, ⟨49, true, (260549/500000)⟩, ⟨14, true, (100399/250000)⟩, ⟨479, true, (230209/1000000)⟩, ⟨126, true, (7261/25000)⟩, ⟨79, true, (112117/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨126, false, (92521/200000)⟩, ⟨78, true, (64581/200000)⟩, ⟨15, true, (41489/125000)⟩, ⟨49, true, (260549/500000)⟩, ⟨14, true, (100399/250000)⟩, ⟨479, true, (230209/1000000)⟩, ⟨126, true, (7261/25000)⟩, ⟨79, true, (112117/1000000)⟩, ⟨127, true, (57491/250000)⟩, ⟨157, true, (3409/31250)⟩, ⟨357, true, (58347/250000)⟩, ⟨257, true, (158321/1000000)⟩, ⟨47, true, (44693/250000)⟩, ⟨268, true, (62573/500000)⟩, ⟨136, true, (85433/500000)⟩, ⟨36, true, (141929/1000000)⟩, ⟨179, true, (30023/250000)⟩, ⟨469, true, (141809/500000)⟩, ⟨17, true, (4057/31250)⟩, ⟨145, true, (69817/500000)⟩, ⟨248, true, (26151/200000)⟩, ⟨346, true, (61023/500000)⟩, ⟨146, true, (32089/100000)⟩, ⟨269, true, (320449/1000000)⟩, ⟨245, true, (329357/1000000)⟩, ⟨239, true, (48367/125000)⟩, ⟨24, true, (330057/1000000)⟩, ⟨347, false, (573247/1000000)⟩, ⟨27, true, (153157/1000000)⟩, ⟨26, true, (144057/1000000)⟩, ⟨456, true, (143357/1000000)⟩, ⟨268, false, (357067/1000000)⟩, ⟨789, true, (113/625)⟩, ⟨457, true, (30583/200000)⟩, ⟨146, false, (5561/12500)⟩, ⟨579, true, (30683/250000)⟩, ⟨269, false, (55557/125000)⟩, ⟨247, true, (382131/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 29, 33, 34, 37, 41, 42, 44, 45, 46, 47, 49, 50, 51, 52, 54, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 50, [61, 40, 23], ⟨469, false, (231523/500000)⟩⟩, ⟨.polynomial 84, [38, 60, 6], ⟨249, true, (35267/50000)⟩⟩, ⟨.polynomial 51, [13, 61, 37], ⟨259, true, (374053/1000000)⟩⟩, ⟨.polynomial 93, [53, 19, 49], ⟨169, true, (76523/250000)⟩⟩, ⟨.polynomial 58, [0, 40], ⟨129, true, (86553/500000)⟩⟩, ⟨.polynomial 59, [1, 39], ⟨149, true, (172979/1000000)⟩⟩, ⟨.polynomial 60, [8], ⟨13, true, (41489/125000)⟩⟩, ⟨.polynomial 61, [26], ⟨134, false, (430183/500000)⟩⟩]
def state89 : List Endpoint := [⟨134, false, (430183/500000)⟩, ⟨13, true, (41489/125000)⟩, ⟨149, true, (172979/1000000)⟩, ⟨129, true, (86553/500000)⟩, ⟨169, true, (76523/250000)⟩, ⟨259, true, (374053/1000000)⟩, ⟨249, true, (35267/50000)⟩, ⟨469, false, (231523/500000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [53, 29, 74, 23, 73, 18, 41], ⟨567, true, (11909/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [53, 18, 27, 74, 75, 39, 31], ⟨467, true, (135017/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [53, 45, 17, 75, 36, 34, 8], ⟨247, true, (382467/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [54, 46, 18, 76, 40, 71, 34], ⟨267, true, (8409/62500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 44, 19, 13, 81, 74, 37], ⟨237, true, (201287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [54, 35, 19, 74, 53, 8], ⟨269, false, (444237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [55, 66, 22, 3, 55], ⟨127, false, (100257/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 67, 23, 4, 12, 68, 66], ⟨579, true, (122821/1000000)⟩⟩]
def state90 : List Endpoint := [⟨579, true, (122821/1000000)⟩, ⟨127, false, (100257/250000)⟩, ⟨269, false, (444237/1000000)⟩, ⟨237, true, (201287/1000000)⟩, ⟨267, true, (8409/62500)⟩, ⟨247, true, (382467/1000000)⟩, ⟨467, true, (135017/1000000)⟩, ⟨567, true, (11909/100000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [56, 33, 39, 77, 57, 10], ⟨146, false, (111173/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [3, 63, 76, 5, 48, 56], ⟨278, false, (292131/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [4, 64, 77, 6, 42, 48, 71], ⟨457, true, (76511/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [5, 65, 78, 7, 80, 18], ⟨467, false, (124851/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 67, 33, 8, 44, 1, 74], ⟨456, true, (71739/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [48, 11, 77, 42, 90, 47, 49], ⟨26, true, (72133/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [49, 12, 78, 43, 15, 26, 40], ⟨16, true, (27689/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,4, true⟩, [50, 13, 79, 44, 50], ⟨346, false, (34523/100000)⟩⟩]
def state91 : List Endpoint := [⟨346, false, (34523/100000)⟩, ⟨16, true, (27689/125000)⟩, ⟨26, true, (72133/500000)⟩, ⟨456, true, (71739/500000)⟩, ⟨467, false, (124851/500000)⟩, ⟨457, true, (76511/500000)⟩, ⟨278, false, (292131/500000)⟩, ⟨146, false, (111173/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨346, false, (34523/100000)⟩, ⟨16, true, (27689/125000)⟩, ⟨26, true, (72133/500000)⟩, ⟨456, true, (71739/500000)⟩, ⟨467, false, (124851/500000)⟩, ⟨457, true, (76511/500000)⟩, ⟨146, false, (111173/250000)⟩, ⟨579, true, (122821/1000000)⟩, ⟨127, false, (100257/250000)⟩, ⟨237, true, (201287/1000000)⟩, ⟨267, true, (8409/62500)⟩, ⟨247, true, (382467/1000000)⟩, ⟨467, true, (135017/1000000)⟩, ⟨567, true, (11909/100000)⟩, ⟨134, false, (430183/500000)⟩, ⟨13, true, (41489/125000)⟩, ⟨169, true, (76523/250000)⟩, ⟨469, false, (231523/500000)⟩, ⟨126, false, (92521/200000)⟩, ⟨49, true, (260549/500000)⟩, ⟨14, true, (100399/250000)⟩, ⟨479, true, (230209/1000000)⟩, ⟨127, true, (57491/250000)⟩, ⟨157, true, (3409/31250)⟩, ⟨257, true, (158321/1000000)⟩, ⟨47, true, (44693/250000)⟩, ⟨268, true, (62573/500000)⟩, ⟨136, true, (85433/500000)⟩, ⟨248, true, (26151/200000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 20, 23, 24, 27, 28, 29, 32, 33, 35, 36, 37, 38, 44, 62, 63, 64, 65, 68, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [6, 38, 12, 39, 20, 1], ⟨17, true, (16289/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [7, 39, 13, 40, 15, 1], ⟨347, false, (572703/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 40, 14, 41, 45, 29], ⟨137, true, (22609/125000)⟩⟩, ⟨.polynomial 62, [5, 55, 50], ⟨24, true, (165133/500000)⟩⟩, ⟨.polynomial 94, [29, 3, 43], ⟨14, true, (100521/250000)⟩⟩, ⟨.polynomial 63, [56, 4, 28], ⟨15, true, (831/2500)⟩⟩, ⟨.polynomial 64, [7, 56, 43], ⟨18, true, (50939/125000)⟩⟩, ⟨.polynomial 65, [16, 52, 48], ⟨239, true, (387287/1000000)⟩⟩]
def state92 : List Endpoint := [⟨239, true, (387287/1000000)⟩, ⟨18, true, (50939/125000)⟩, ⟨15, true, (831/2500)⟩, ⟨14, true, (100521/250000)⟩, ⟨24, true, (165133/500000)⟩, ⟨137, true, (22609/125000)⟩, ⟨347, false, (572703/1000000)⟩, ⟨17, true, (16289/125000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 66, [55, 54, 11], ⟨245, true, (164739/500000)⟩⟩, ⟨.polynomial 108, [20, 31, 48], ⟨124, true, (705431/1000000)⟩⟩, ⟨.polynomial 106, [21, 55, 31], ⟨249, true, (176419/250000)⟩⟩, ⟨.polynomial 87, [35, 56, 18], ⟨259, true, (187071/500000)⟩⟩, ⟨.polynomial 67, [22, 57, 46], ⟨269, true, (10017/31250)⟩⟩, ⟨.polynomial 102, [23, 39, 48], ⟨278, true, (35269/100000)⟩⟩, ⟨.polynomial 71, [53, 26, 52], ⟨146, true, (321017/1000000)⟩⟩, ⟨.polynomial 75, [63, 4, 7, 43, 45], ⟨234, true, (2653/20000)⟩⟩]
def state93 : List Endpoint := [⟨234, true, (2653/20000)⟩, ⟨146, true, (321017/1000000)⟩, ⟨278, true, (35269/100000)⟩, ⟨269, true, (10017/31250)⟩, ⟨259, true, (187071/500000)⟩, ⟨249, true, (176419/250000)⟩, ⟨124, true, (705431/1000000)⟩, ⟨245, true, (164739/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 76, [12, 56, 35, 7, 47], ⟨45, true, (9237/40000)⟩⟩, ⟨.polynomial 9, [1, 2, 64, 60, 49], ⟨346, true, (122219/1000000)⟩⟩, ⟨.polynomial 107, [13, 56, 19, 57, 24], ⟨17, true, (65207/500000)⟩⟩, ⟨.polynomial 96, [66, 35, 6, 4, 37], ⟨469, true, (283971/1000000)⟩⟩, ⟨.polynomial 104, [31, 56, 6, 59, 28], ⟨478, true, (34097/200000)⟩⟩, ⟨.polynomial 89, [60, 55, 42, 59, 25], ⟨179, true, (120377/1000000)⟩⟩, ⟨.polynomial 80, [5, 19, 27, 37, 73, 65, 51], ⟨47, true, (44809/250000)⟩⟩, ⟨.polynomial 91, [14, 1, 63, 45, 11, 62, 54], ⟨157, true, (27337/250000)⟩⟩]
def state94 : List Endpoint := [⟨157, true, (27337/250000)⟩, ⟨47, true, (44809/250000)⟩, ⟨179, true, (120377/1000000)⟩, ⟨478, true, (34097/200000)⟩, ⟨469, true, (283971/1000000)⟩, ⟨17, true, (65207/500000)⟩, ⟨346, true, (122219/1000000)⟩, ⟨45, true, (9237/40000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨157, true, (27337/250000)⟩, ⟨47, true, (44809/250000)⟩, ⟨179, true, (120377/1000000)⟩, ⟨478, true, (34097/200000)⟩, ⟨469, true, (283971/1000000)⟩, ⟨17, true, (65207/500000)⟩, ⟨346, true, (122219/1000000)⟩, ⟨146, true, (321017/1000000)⟩, ⟨269, true, (10017/31250)⟩, ⟨249, true, (176419/250000)⟩, ⟨124, true, (705431/1000000)⟩, ⟨239, true, (387287/1000000)⟩, ⟨18, true, (50939/125000)⟩, ⟨15, true, (831/2500)⟩, ⟨14, true, (100521/250000)⟩, ⟨24, true, (165133/500000)⟩, ⟨347, false, (572703/1000000)⟩, ⟨456, true, (71739/500000)⟩, ⟨146, false, (111173/250000)⟩, ⟨579, true, (122821/1000000)⟩, ⟨247, true, (382467/1000000)⟩, ⟨567, true, (11909/100000)⟩, ⟨13, true, (41489/125000)⟩, ⟨469, false, (231523/500000)⟩, ⟨126, false, (92521/200000)⟩, ⟨479, true, (230209/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 9, 11, 13, 14, 16, 17, 18, 19, 20, 22, 27, 30, 31, 35, 37, 39, 41, 42, 45, 53, 55, 56, 57, 58, 59, 60, 62, 63, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 35, [38, 2, 8, 34, 9, 33, 23], ⟨127, true, (230287/1000000)⟩⟩, ⟨.polynomial 36, [44, 34, 14, 36, 23, 22, 27], ⟨67, true, (68621/500000)⟩⟩, ⟨.polynomial 99, [17, 4, 16, 39, 46, 27, 30], ⟨79, true, (112447/1000000)⟩⟩, ⟨.polynomial 39, [13, 33, 10, 40, 41, 5, 27], ⟨479, true, (28819/125000)⟩⟩, ⟨.polynomial 41, [5, 9, 38], ⟨14, true, (8053/20000)⟩⟩, ⟨.polynomial 92, [46, 10, 5], ⟨15, true, (166381/500000)⟩⟩, ⟨.polynomial 83, [47, 3, 25], ⟨59, true, (82067/250000)⟩⟩, ⟨.polynomial 44, [5, 47, 38], ⟨78, true, (161621/500000)⟩⟩]
def state95 : List Endpoint := [⟨78, true, (161621/500000)⟩, ⟨59, true, (82067/250000)⟩, ⟨15, true, (166381/500000)⟩, ⟨14, true, (8053/20000)⟩, ⟨479, true, (28819/125000)⟩, ⟨79, true, (112447/1000000)⟩, ⟨67, true, (68621/500000)⟩, ⟨127, true, (230287/1000000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 49, [28, 7, 42], ⟨124, true, (352877/500000)⟩⟩, ⟨.polynomial 84, [29, 46, 5], ⟨249, true, (706019/1000000)⟩⟩, ⟨.polynomial 56, [44, 13, 42], ⟨148, true, (71297/200000)⟩⟩, ⟨.polynomial 93, [44, 13, 41], ⟨169, true, (306377/1000000)⟩⟩, ⟨.polynomial 59, [0, 30], ⟨149, true, (43299/250000)⟩⟩, ⟨.polynomial 60, [7], ⟨13, true, (166381/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [43, 14, 19, 55, 56, 31, 21], ⟨467, true, (2111/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [42, 19, 23, 53, 43, 2], ⟨146, false, (222287/500000)⟩⟩]
def state96 : List Endpoint := [⟨146, false, (222287/500000)⟩, ⟨467, true, (2111/15625)⟩, ⟨13, true, (166381/500000)⟩, ⟨149, true, (43299/250000)⟩, ⟨169, true, (306377/1000000)⟩, ⟨148, true, (71297/200000)⟩, ⟨249, true, (706019/1000000)⟩, ⟨124, true, (352877/500000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨146, false, (222287/500000)⟩, ⟨467, true, (2111/15625)⟩, ⟨13, true, (166381/500000)⟩, ⟨148, true, (71297/200000)⟩, ⟨249, true, (706019/1000000)⟩, ⟨124, true, (352877/500000)⟩, ⟨78, true, (161621/500000)⟩, ⟨59, true, (82067/250000)⟩, ⟨14, true, (8053/20000)⟩, ⟨479, true, (28819/125000)⟩, ⟨17, true, (65207/500000)⟩, ⟨346, true, (122219/1000000)⟩, ⟨146, true, (321017/1000000)⟩, ⟨269, true, (10017/31250)⟩, ⟨239, true, (387287/1000000)⟩, ⟨18, true, (50939/125000)⟩, ⟨347, false, (572703/1000000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 5, 6, 7, 8, 9, 11, 12, 21, 22, 23, 24, 27, 28, 32, 49, 50, 51, 52, 53, 55, 57] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [16, 1, 19, 11, 2, 8, 10], ⟨16, true, (55589/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [1, 18, 2, 19, 9, 0], ⟨17, true, (16343/125000)⟩⟩]
def state97 : List Endpoint := [⟨17, true, (16343/125000)⟩, ⟨16, true, (55589/250000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-50939/125000),[])]
def factor1 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-82067/250000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-387287/1000000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-706019/1000000),[])]
def factor5 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-352877/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-71297/200000),[])]
def factor7 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-122219/1000000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-16343/125000),[])]
def factor9 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-321017/1000000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-161621/500000),[])]
def factor12 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-28819/125000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-10017/31250),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
def factor15 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state97, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (50939/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((50939/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (82067/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((82067/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (387287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((387287/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (706019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((706019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (352877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((352877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (71297/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((71297/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (122219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((122219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (16343/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((16343/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (321017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((321017/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (161621/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((161621/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (28819/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((28819/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (10017/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((10017/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(90057/200000)), ((31/251),(61151/125000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((135557/250000),(220/251)), ((444049/1000000),(814687/1000000)), ((43301/200000),(110189/200000)), ((43301/200000),(544511/1000000)), ((446747/1000000),(774121/1000000)), ((163501/200000),1), ((31/251),(52001/100000)), ((31/251),(6899/15625)), ((163501/200000),1)]

def box0 : Box := [((31/251),(468983/1000000)), ((31/251),(61151/125000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((135557/250000),(220/251)), ((429631/1000000),(816209/1000000)), ((43301/200000),(561747/1000000)), ((70447/500000),(110777/200000)), ((435551/1000000),(156699/200000)), ((163501/200000),1), ((31/251),(52001/100000)), ((31/251),(6899/15625)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(468983/1000000)⟩, ⟨1,12,false,(501971/1000000)⟩, ⟨2,1,false,(61151/125000)⟩, ⟨3,10,true,(163501/200000)⟩, ⟨4,12,false,(6899/15625)⟩, ⟨5,5,true,(135557/250000)⟩, ⟨6,11,false,(52001/100000)⟩, ⟨7,6,false,(816209/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmpmmppm.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(90057/200000)), ((31/251),(61151/125000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((135557/250000),(220/251)), ((444049/1000000),(816209/1000000)), ((43301/200000),(110189/200000)), ((43301/200000),(110777/200000)), ((446747/1000000),(774121/1000000)), ((163501/200000),1), ((31/251),(52001/100000)), ((31/251),(6899/15625)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,8,true,(173633/1000000)⟩, ⟨9,7,false,(277739/500000)⟩, ⟨10,8,true,(43301/200000)⟩, ⟨11,9,true,(446747/1000000)⟩, ⟨12,9,false,(774121/1000000)⟩, ⟨13,6,true,(444049/1000000)⟩, ⟨14,7,false,(110189/200000)⟩, ⟨15,0,false,(90057/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨7,6,false,(814687/1000000)⟩, ⟨16,8,false,(544511/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state97, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmppm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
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
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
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
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  exact coordinate_bounds p hbox hs hstate97


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,0) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((248900080957/50200000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-947654697407/10040000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5930933001/50000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1660161179/40000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-17768399/787512500))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-416248262201/6275000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((642257024953/31375000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((870944341/25000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-182959240179/2008000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((2119/250000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-981197257761/25100000000000))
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
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2019909130367/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1409339869463/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (315050517059/490234375000)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨148, false, (189/251)⟩, ⟨389, false, (3405990772957/5020000000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨139, false, (628134955993/980468750000)⟩, ⟨138, false, (3440738672957/5020000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (27929037631/63001000000)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨128, false, (5244619781/6300100000)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (6579854846901/10040000000000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨25, false, (4164071722643/6275000000000)⟩, ⟨24, false, (4133906397643/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1466114427043/5020000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨349, true, (32759370629/98046875000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (232476739/630010000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2198177667/12600200000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (315050517059/490234375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((315050517059/490234375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (7195413007/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((7195413007/15625000000))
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
    cap_seed hs (3,8,9) true (3405990772957/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((3405990772957/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (105064769013/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((105064769013/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (628134955993/980468750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((628134955993/980468750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (3440738672957/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((3440738672957/5020000000000))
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
    cap_seed hs (2,6,8) false (27929037631/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((27929037631/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (14479965837/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((14479965837/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (5244619781/6300100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((5244619781/6300100000))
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
    cap_seed hs (2,5,8) false (10402022333/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((10402022333/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (6525815931/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((6525815931/7875125000))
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
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6579854846901/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6579854846901/10040000000000))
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
    cap_seed hs (0,3,4) true (10380733517/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10380733517/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (4164071722643/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((4164071722643/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (4133906397643/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((4133906397643/6275000000000))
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
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1466114427043/5020000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1466114427043/5020000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (32759370629/98046875000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-32759370629/98046875000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (232476739/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-232476739/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,2,4,9⟩
def clause : Clause := [[(1,[26, 469]), (-1,[46, 269]), (-1,[69, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(1,[237, 59]), (-1,[379, 25]), (-1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 7 2 4 5 9
def clause : Clause := [[(-1,[245, 79]), (-1,[459, 27]), (1,[259, 47]), (-1,[249, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(-1,[168, 249]), (1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 3 7 8
def clause : Clause := [[(1,[37, 289]), (-1,[378, 29]), (-1,[78, 239]), (-1,[38, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 0 2 8 9
def clause : Clause := [[(-1,[28, 369]), (1,[289, 36]), (-1,[89, 236]), (-1,[29, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (1,[578, 14]), (-1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (-1,[124, 57]), (1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 2 4 6 9
def clause : Clause := [[(-1,[246, 189]), (1,[469, 128]), (-1,[269, 148]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(-1,[35, 167]), (1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,0,2,5,9⟩
def clause : Clause := [[(-1,[24, 459]), (1,[45, 249]), (-1,[49, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,5,1,7,9⟩
def clause : Clause := [[(-1,[156, 679]), (1,[567, 169]), (-1,[569, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,0,2,7,8⟩
def clause : Clause := [[(-1,[29, 789]), (1,[79, 289]), (-1,[89, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 4 6 7 8 9
def clause : Clause := [[(-1,[678, 249]), (-1,[789, 246]), (1,[689, 247]), (-1,[679, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 9 0 3 5 7
def clause : Clause := [[(-1,[35, 479]), (1,[357, 49]), (-1,[57, 349]), (-1,[37, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 3 7 9
def clause : Clause := [[(1,[237, 169]), (-1,[379, 126]), (-1,[279, 136]), (-1,[239, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(-1,[147, 689]), (-1,[178, 469]), (1,[478, 169]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(1,[267, 689]), (-1,[268, 679]), (-1,[269, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨2,0,4,5,1⟩
def clause : Clause := [[(-1,[24, 125]), (1,[25, 124]), (-1,[12, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (1,[257, 49]), (-1,[57, 249]), (-1,[27, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (4,1,6,9)
def clause : Clause := [[(1,[146]), (-1,[469]), (1,[149]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨9,2,5,6,7⟩
def clause : Clause := [[(-1,[259, 679]), (1,[269, 579]), (-1,[279, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C58.terms (by simpa [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 69, 46], ⟨126, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [17, 70, 65], ⟨469, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [98, 88, 95, 92, 29], ⟨13, true, (114223/1000000)⟩⟩, ⟨.polynomial 3, [99, 73, 96, 78, 31], ⟨123, true, (111099/1000000)⟩⟩, ⟨.polynomial 4, [99, 69, 97, 71, 21], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [75, 69, 74, 70, 21], ⟨126, true, (230777/1000000)⟩⟩, ⟨.polynomial 5, [22, 5, 75, 71, 76], ⟨269, false, (124939/200000)⟩⟩, ⟨.polynomial 6, [76, 69, 75, 71, 23], ⟨268, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨268, true, (103239/1000000)⟩, ⟨269, false, (124939/200000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨123, true, (111099/1000000)⟩, ⟨13, true, (114223/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [4, 68, 81, 69, 14], ⟨234, true, (2731/25000)⟩⟩, ⟨.polynomial 8, [0, 55, 78, 70, 26], ⟨346, true, (108409/1000000)⟩⟩, ⟨.polynomial 9, [1, 54, 80, 70, 18], ⟨248, true, (108409/1000000)⟩⟩, ⟨.polynomial 10, [0, 58, 78, 59, 29], ⟨489, true, (56933/500000)⟩⟩, ⟨.polynomial 11, [81, 55, 79, 58, 29], ⟨469, true, (230777/1000000)⟩⟩, ⟨.polynomial 12, [74, 46, 71, 58, 15], ⟨137, true, (120173/1000000)⟩⟩, ⟨.polynomial 13, [102, 78, 93, 83, 12], ⟨26, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [84, 57, 81, 61, 14], ⟨456, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨489, true, (56933/500000)⟩, ⟨248, true, (108409/1000000)⟩, ⟨346, true, (108409/1000000)⟩, ⟨234, true, (2731/25000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [107, 67, 92, 89, 25], ⟨38, true, (4231/40000)⟩⟩, ⟨.polynomial 16, [97, 48, 93, 52, 38], ⟨689, true, (120173/1000000)⟩⟩, ⟨.polynomial 17, [91, 6, 80, 78, 21], ⟨248, true, (55367/500000)⟩⟩, ⟨.polynomial 18, [102, 7, 95, 66, 43], ⟨589, true, (116663/1000000)⟩⟩, ⟨.polynomial 19, [83, 2, 82, 49, 13], ⟨789, true, (15151/125000)⟩⟩, ⟨.polynomial 20, [73, 115, 84, 111, 93, 106, 43], ⟨237, true, (13943/100000)⟩⟩, ⟨.polynomial 21, [91, 103, 9, 115, 86, 111, 38], ⟨16, true, (123163/1000000)⟩⟩, ⟨.polynomial 22, [94, 100, 70, 115, 90, 108, 36], ⟨47, true, (131659/1000000)⟩⟩]
def state2 : List Endpoint := [⟨47, true, (131659/1000000)⟩, ⟨16, true, (123163/1000000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (15151/125000)⟩, ⟨589, true, (116663/1000000)⟩, ⟨248, true, (55367/500000)⟩, ⟨689, true, (120173/1000000)⟩, ⟨38, true, (4231/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [58, 15, 78, 94, 81, 93, 40], ⟨136, true, (34503/250000)⟩⟩, ⟨.polynomial 24, [67, 6, 60, 96, 65, 94, 42], ⟨568, true, (95839/1000000)⟩⟩, ⟨.polynomial 25, [61, 93, 57, 95, 60, 7, 43], ⟨689, true, (138487/1000000)⟩⟩, ⟨.polynomial 26, [80, 22, 105, 99, 10, 90, 36], ⟨37, true, (26579/200000)⟩⟩, ⟨.polynomial 27, [119, 82, 104, 102, 23, 83, 37], ⟨36, true, (95303/1000000)⟩⟩, ⟨.polynomial 28, [75, 81, 65, 88, 74, 83, 34], ⟨467, true, (12813/125000)⟩⟩, ⟨.polynomial 29, [75, 81, 63, 89, 74, 82, 35], ⟨478, true, (25901/200000)⟩⟩, ⟨.polynomial 30, [121, 76, 116, 92, 3, 81, 56], ⟨357, true, (43429/250000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (43429/250000)⟩, ⟨478, true, (25901/200000)⟩, ⟨467, true, (12813/125000)⟩, ⟨36, true, (95303/1000000)⟩, ⟨37, true, (26579/200000)⟩, ⟨689, true, (138487/1000000)⟩, ⟨568, true, (95839/1000000)⟩, ⟨136, true, (34503/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨357, true, (43429/250000)⟩, ⟨478, true, (25901/200000)⟩, ⟨467, true, (12813/125000)⟩, ⟨36, true, (95303/1000000)⟩, ⟨689, true, (138487/1000000)⟩, ⟨568, true, (95839/1000000)⟩, ⟨136, true, (34503/250000)⟩, ⟨47, true, (131659/1000000)⟩, ⟨16, true, (123163/1000000)⟩, ⟨237, true, (13943/100000)⟩, ⟨789, true, (15151/125000)⟩, ⟨589, true, (116663/1000000)⟩, ⟨248, true, (55367/500000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨469, true, (230777/1000000)⟩, ⟨346, true, (108409/1000000)⟩, ⟨234, true, (2731/25000)⟩, ⟨268, true, (103239/1000000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨13, true, (114223/1000000)⟩, ⟨469, false, (100899/200000)⟩, ⟨126, false, (100899/200000)⟩, ⟨189, false, (315050517059/490234375000)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (27929037631/63001000000)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨128, false, (5244619781/6300100000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (232476739/630010000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 88, 92, 93, 94, 95, 96, 98, 99, 101, 102, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 125, 127, 128] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [85, 56, 79, 62, 84, 57, 42], ⟨578, true, (25159/200000)⟩⟩, ⟨.polynomial 32, [93, 56, 76, 86, 92, 62, 43], ⟨257, true, (131659/1000000)⟩⟩, ⟨.polynomial 33, [76, 49, 73, 59, 75, 53, 24], ⟨127, true, (196509/1000000)⟩⟩, ⟨.polynomial 34, [77, 49, 74, 59, 76, 53, 25], ⟨128, true, (16683/50000)⟩⟩, ⟨.polynomial 35, [48, 0, 74, 54, 75, 52, 28], ⟨267, true, (102117/1000000)⟩⟩, ⟨.polynomial 36, [94, 56, 91, 71, 26, 58, 32], ⟨67, true, (49299/500000)⟩⟩, ⟨.polynomial 37, [81, 50, 64, 76, 80, 53, 29], ⟨479, true, (196509/1000000)⟩⟩, ⟨.polynomial 38, [21, 95, 81], ⟨24, true, (288863/1000000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (288863/1000000)⟩, ⟨479, true, (196509/1000000)⟩, ⟨67, true, (49299/500000)⟩, ⟨267, true, (102117/1000000)⟩, ⟨128, true, (16683/50000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨257, true, (131659/1000000)⟩, ⟨578, true, (25159/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [15, 90, 65], ⟨14, true, (317659/1000000)⟩⟩, ⟨.polynomial 40, [16, 87, 2], ⟨49, true, (26323/62500)⟩⟩, ⟨.polynomial 41, [18, 90, 60], ⟨18, true, (309163/1000000)⟩⟩, ⟨.polynomial 42, [5, 91, 56], ⟨78, true, (142299/500000)⟩⟩, ⟨.polynomial 43, [6, 90, 56], ⟨69, true, (142299/500000)⟩⟩, ⟨.polynomial 44, [22, 83, 76], ⟨239, true, (32543/100000)⟩⟩, ⟨.polynomial 45, [88, 86, 27], ⟨245, true, (288863/1000000)⟩⟩, ⟨.polynomial 46, [51, 89, 35], ⟨146, false, (276359/500000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (276359/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (142299/500000)⟩, ⟨78, true, (142299/500000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨49, true, (26323/62500)⟩, ⟨14, true, (317659/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [52, 13, 73], ⟨247, false, (293493/500000)⟩⟩, ⟨.polynomial 48, [91, 52, 33], ⟨269, false, (276359/500000)⟩⟩, ⟨.polynomial 49, [16, 88, 70], ⟨259, true, (317659/1000000)⟩⟩, ⟨.polynomial 50, [14, 38, 64], ⟨278, true, (74589/250000)⟩⟩, ⟨.polynomial 51, [15, 90, 64], ⟨269, true, (288117/1000000)⟩⟩, ⟨.polynomial 52, [38, 87, 23], ⟨347, true, (303913/1000000)⟩⟩, ⟨.polynomial 53, [79, 24, 73], ⟨146, true, (36063/125000)⟩⟩, ⟨.polynomial 54, [80, 24, 71], ⟨148, true, (63101/200000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (63101/200000)⟩, ⟨146, true, (36063/125000)⟩, ⟨347, true, (303913/1000000)⟩, ⟨269, true, (288117/1000000)⟩, ⟨278, true, (74589/250000)⟩, ⟨259, true, (317659/1000000)⟩, ⟨269, false, (276359/500000)⟩, ⟨247, false, (293493/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [79, 23, 72], ⟨158, true, (62359/200000)⟩⟩, ⟨.polynomial 56, [74, 7], ⟨129, true, (64129/500000)⟩⟩, ⟨.polynomial 57, [75, 10], ⟨149, true, (64129/500000)⟩⟩, ⟨.polynomial 58, [113], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 59, [96], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [72, 46, 117, 32, 114, 29, 90], ⟨567, true, (102111/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [72, 87, 112, 37, 113, 89, 84], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [71, 86, 113, 116, 23, 16, 106], ⟨247, true, (345951/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (345951/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (102111/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨158, true, (62359/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨247, true, (345951/1000000)⟩, ⟨579, true, (28993/250000)⟩, ⟨567, true, (102111/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨158, true, (62359/200000)⟩, ⟨148, true, (63101/200000)⟩, ⟨146, true, (36063/125000)⟩, ⟨347, true, (303913/1000000)⟩, ⟨269, true, (288117/1000000)⟩, ⟨278, true, (74589/250000)⟩, ⟨259, true, (317659/1000000)⟩, ⟨247, false, (293493/500000)⟩, ⟨245, true, (288863/1000000)⟩, ⟨239, true, (32543/100000)⟩, ⟨69, true, (142299/500000)⟩, ⟨78, true, (142299/500000)⟩, ⟨18, true, (309163/1000000)⟩, ⟨49, true, (26323/62500)⟩, ⟨14, true, (317659/1000000)⟩, ⟨24, true, (288863/1000000)⟩, ⟨479, true, (196509/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨36, true, (95303/1000000)⟩, ⟨689, true, (138487/1000000)⟩, ⟨568, true, (95839/1000000)⟩, ⟨136, true, (34503/250000)⟩, ⟨789, true, (15151/125000)⟩, ⟨589, true, (116663/1000000)⟩, ⟨248, true, (55367/500000)⟩, ⟨456, true, (102863/1000000)⟩, ⟨26, true, (102863/1000000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨234, true, (2731/25000)⟩, ⟨126, true, (230777/1000000)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨268, false, (27929037631/63001000000)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨128, false, (5244619781/6300100000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 50, 52, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 117, 119, 120, 121, 122, 123, 125] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [52, 63, 85, 86, 88, 32, 9], ⟨467, true, (60969/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 64, 86, 87, 88, 67, 9], ⟨478, true, (75281/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [53, 3, 84, 88, 35, 78, 13], ⟨267, true, (122227/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [53, 29, 20, 86, 95, 83, 19], ⟨236, true, (117661/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [54, 33, 86, 22, 96, 84, 20], ⟨237, true, (16847/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [53, 14, 41, 83, 53], ⟨126, false, (494991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [54, 15, 42, 84, 53, 12], ⟨269, false, (240691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [55, 16, 43, 85, 42, 80], ⟨346, true, (109593/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (109593/1000000)⟩, ⟨269, false, (240691/500000)⟩, ⟨126, false, (494991/1000000)⟩, ⟨237, true, (16847/100000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨267, true, (122227/1000000)⟩, ⟨478, true, (75281/500000)⟩, ⟨467, true, (60969/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [56, 17, 44, 86, 85, 13], ⟨469, true, (242043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 18, 45, 87, 22, 74, 71], ⟨569, true, (41737/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, true⟩, [58, 74, 34, 10, 59, 50], ⟨347, false, (657013/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 75, 35, 11, 24, 76, 73], ⟨579, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [26, 11, 9, 90, 92, 84, 81], ⟨368, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [60, 4, 24, 91, 92, 19], ⟨126, true, (241737/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [61, 5, 25, 92, 45, 88], ⟨268, true, (27509/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [62, 6, 26, 93, 63, 20], ⟨146, false, (481769/1000000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (481769/1000000)⟩, ⟨268, true, (27509/250000)⟩, ⟨126, true, (241737/1000000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (116837/1000000)⟩, ⟨347, false, (657013/1000000)⟩, ⟨569, true, (41737/250000)⟩, ⟨469, true, (242043/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [63, 7, 27, 94, 63], ⟨469, false, (247689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [64, 8, 28, 95, 63, 20, 79], ⟨156, false, (559063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [65, 9, 29, 96, 61, 55], ⟨169, false, (413257/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 42, 94, 19, 110, 40, 103], ⟨17, true, (116837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 4,5, false⟩, [64, 80, 5, 6, 35, 87, 86], ⟨456, true, (118913/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [14, 77, 96, 18, 63, 62], ⟨278, false, (623473/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [15, 78, 97, 19, 37, 1, 87], ⟨457, true, (27169/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [16, 79, 98, 20, 97, 49], ⟨789, true, (160831/1000000)⟩⟩]
def state10 : List Endpoint := [⟨789, true, (160831/1000000)⟩, ⟨457, true, (27169/200000)⟩, ⟨278, false, (623473/1000000)⟩, ⟨456, true, (118913/1000000)⟩, ⟨17, true, (116837/1000000)⟩, ⟨169, false, (413257/1000000)⟩, ⟨156, false, (559063/1000000)⟩, ⟨469, false, (247689/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 81, 9, 21, 39, 1, 90], ⟨456, true, (129777/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 2,8, true⟩, [66, 1, 100, 37, 66], ⟨278, false, (77833/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [66, 90, 60, 36, 118, 48, 117], ⟨27, true, (59927/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [16, 26, 98, 19, 119, 49, 0], ⟨26, true, (125203/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [66, 85, 15, 99, 32, 8, 47], ⟨16, true, (179593/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,8, true⟩, [67, 86, 16, 100, 109, 3], ⟨268, false, (77147/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [68, 87, 17, 101, 19, 102], ⟨346, false, (407923/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [15, 92, 30, 95, 53, 122, 3], ⟨27, true, (5481/40000)⟩⟩]
def state11 : List Endpoint := [⟨27, true, (5481/40000)⟩, ⟨346, false, (407923/1000000)⟩, ⟨268, false, (77147/200000)⟩, ⟨16, true, (179593/1000000)⟩, ⟨26, true, (125203/1000000)⟩, ⟨27, true, (59927/500000)⟩, ⟨278, false, (77833/125000)⟩, ⟨456, true, (129777/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨27, true, (5481/40000)⟩, ⟨346, false, (407923/1000000)⟩, ⟨268, false, (77147/200000)⟩, ⟨16, true, (179593/1000000)⟩, ⟨26, true, (125203/1000000)⟩, ⟨456, true, (129777/1000000)⟩, ⟨789, true, (160831/1000000)⟩, ⟨457, true, (27169/200000)⟩, ⟨17, true, (116837/1000000)⟩, ⟨169, false, (413257/1000000)⟩, ⟨156, false, (559063/1000000)⟩, ⟨469, false, (247689/500000)⟩, ⟨146, false, (481769/1000000)⟩, ⟨368, true, (122469/1000000)⟩, ⟨579, true, (116837/1000000)⟩, ⟨569, true, (41737/250000)⟩, ⟨469, true, (242043/1000000)⟩, ⟨346, true, (109593/1000000)⟩, ⟨269, false, (240691/500000)⟩, ⟨126, false, (494991/1000000)⟩, ⟨237, true, (16847/100000)⟩, ⟨236, true, (117661/1000000)⟩, ⟨267, true, (122227/1000000)⟩, ⟨478, true, (75281/500000)⟩, ⟨467, true, (60969/500000)⟩, ⟨567, true, (102111/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (64129/500000)⟩, ⟨129, true, (64129/500000)⟩, ⟨158, true, (62359/200000)⟩, ⟨247, false, (293493/500000)⟩, ⟨49, true, (26323/62500)⟩, ⟨479, true, (196509/1000000)⟩, ⟨127, true, (196509/1000000)⟩, ⟨36, true, (95303/1000000)⟩, ⟨568, true, (95839/1000000)⟩, ⟨136, true, (34503/250000)⟩, ⟨589, true, (116663/1000000)⟩, ⟨248, true, (55367/500000)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨28, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 46, 52, 55, 56, 57, 59, 60, 62, 63, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 118, 120, 121, 122, 123, 124] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [12, 61, 24, 64, 76, 19], ⟨267, false, (142967/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [13, 62, 25, 65, 44, 2], ⟨347, false, (123369/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [14, 63, 26, 66, 73, 39], ⟨137, true, (16061/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [13, 64, 28, 66, 87, 30, 38], ⟨37, true, (20217/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [13, 60, 62, 65, 23, 49], ⟨127, false, (376479/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [14, 61, 63, 66, 45, 16], ⟨479, false, (7521/20000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 5,8, true⟩, [15, 62, 64, 67, 36, 42, 44], ⟨578, true, (37281/250000)⟩⟩, ⟨.polynomial 60, [11, 90, 83], ⟨24, true, (311203/1000000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (311203/1000000)⟩, ⟨578, true, (37281/250000)⟩, ⟨479, false, (7521/20000)⟩, ⟨127, false, (376479/1000000)⟩, ⟨37, true, (20217/100000)⟩, ⟨137, true, (16061/100000)⟩, ⟨347, false, (123369/200000)⟩, ⟨267, false, (142967/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 61, [90, 16, 71], ⟨15, true, (302837/1000000)⟩⟩, ⟨.polynomial 62, [12, 89, 69], ⟨18, true, (365593/1000000)⟩⟩, ⟨.polynomial 63, [30, 83, 77], ⟨239, true, (35447/100000)⟩⟩, ⟨.polynomial 64, [87, 85, 16], ⟨245, true, (315777/1000000)⟩⟩, ⟨.polynomial 65, [34, 85, 68], ⟨269, true, (308227/1000000)⟩⟩, ⟨.polynomial 66, [30, 81, 29], ⟨349, true, (111159/250000)⟩⟩, ⟨.polynomial 67, [83, 27, 71], ⟨378, true, (308469/1000000)⟩⟩, ⟨.polynomial 68, [79, 39, 76], ⟨146, true, (153969/500000)⟩⟩]
def state13 : List Endpoint := [⟨146, true, (153969/500000)⟩, ⟨378, true, (308469/1000000)⟩, ⟨349, true, (111159/250000)⟩, ⟨269, true, (308227/1000000)⟩, ⟨245, true, (315777/1000000)⟩, ⟨239, true, (35447/100000)⟩, ⟨18, true, (365593/1000000)⟩, ⟨15, true, (302837/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [80, 39, 75], ⟨148, true, (168281/500000)⟩⟩, ⟨.polynomial 70, [80, 42, 78], ⟨156, true, (288111/1000000)⟩⟩, ⟨.polynomial 71, [81, 11, 77], ⟨158, true, (83781/250000)⟩⟩, ⟨.polynomial 4, [11, 48, 105, 94, 68], ⟨29, true, (4767/40000)⟩⟩, ⟨.polynomial 72, [98, 95, 9, 59, 64], ⟨234, true, (118419/1000000)⟩⟩, ⟨.polynomial 5, [98, 8, 97, 50, 69], ⟨126, true, (12883/50000)⟩⟩, ⟨.polynomial 6, [98, 94, 61, 9, 70], ⟨268, true, (112577/1000000)⟩⟩, ⟨.polynomial 73, [15, 88, 55, 11, 71], ⟨45, true, (36951/200000)⟩⟩]
def state14 : List Endpoint := [⟨45, true, (36951/200000)⟩, ⟨268, true, (112577/1000000)⟩, ⟨126, true, (12883/50000)⟩, ⟨234, true, (118419/1000000)⟩, ⟨29, true, (4767/40000)⟩, ⟨158, true, (83781/250000)⟩, ⟨156, true, (288111/1000000)⟩, ⟨148, true, (168281/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [3, 8, 100, 95, 73], ⟨346, true, (2881/25000)⟩⟩, ⟨.polynomial 9, [4, 8, 102, 95, 68], ⟨248, true, (119107/1000000)⟩⟩, ⟨.polynomial 11, [102, 54, 101, 10, 75], ⟨469, true, (257431/1000000)⟩⟩, ⟨.polynomial 74, [5, 83, 14, 88, 36], ⟨267, true, (31837/250000)⟩⟩, ⟨.polynomial 75, [12, 84, 1, 89, 37], ⟨467, true, (127231/1000000)⟩⟩, ⟨.polynomial 76, [11, 85, 44, 90, 38], ⟨567, true, (102407/1000000)⟩⟩, ⟨.polynomial 77, [64, 86, 103, 91, 29], ⟨179, true, (47081/500000)⟩⟩, ⟨.polynomial 78, [11, 37, 110, 104, 75], ⟨79, true, (5969/62500)⟩⟩]
def state15 : List Endpoint := [⟨79, true, (5969/62500)⟩, ⟨179, true, (47081/500000)⟩, ⟨567, true, (102407/1000000)⟩, ⟨467, true, (127231/1000000)⟩, ⟨267, true, (31837/250000)⟩, ⟨469, true, (257431/1000000)⟩, ⟨248, true, (119107/1000000)⟩, ⟨346, true, (2881/25000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 79, [93, 11, 101, 109, 29, 108, 63], ⟨136, true, (154163/1000000)⟩⟩, ⟨.polynomial 24, [15, 7, 93, 21, 14, 109, 82], ⟨568, true, (21643/200000)⟩⟩, ⟨.polynomial 80, [91, 109, 40, 110, 90, 8, 65], ⟨689, true, (154307/1000000)⟩⟩, ⟨.polynomial 81, [11, 32, 42, 62, 117, 106, 77], ⟨47, true, (37683/250000)⟩⟩, ⟨.polynomial 27, [121, 104, 115, 57, 16, 49, 80], ⟨36, true, (120527/1000000)⟩⟩, ⟨.polynomial 82, [121, 70, 119, 23, 33, 102, 90], ⟨357, true, (10023/50000)⟩⟩, ⟨.polynomial 83, [30, 52, 113, 120, 18, 45, 91], ⟨257, true, (28367/200000)⟩⟩, ⟨.polynomial 84, [106, 17, 112, 6, 28, 100, 48], ⟨237, true, (172447/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (172447/1000000)⟩, ⟨257, true, (28367/200000)⟩, ⟨357, true, (10023/50000)⟩, ⟨36, true, (120527/1000000)⟩, ⟨47, true, (37683/250000)⟩, ⟨689, true, (154307/1000000)⟩, ⟨568, true, (21643/200000)⟩, ⟨136, true, (154163/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨237, true, (172447/1000000)⟩, ⟨257, true, (28367/200000)⟩, ⟨357, true, (10023/50000)⟩, ⟨36, true, (120527/1000000)⟩, ⟨47, true, (37683/250000)⟩, ⟨689, true, (154307/1000000)⟩, ⟨568, true, (21643/200000)⟩, ⟨136, true, (154163/1000000)⟩, ⟨79, true, (5969/62500)⟩, ⟨179, true, (47081/500000)⟩, ⟨567, true, (102407/1000000)⟩, ⟨467, true, (127231/1000000)⟩, ⟨267, true, (31837/250000)⟩, ⟨248, true, (119107/1000000)⟩, ⟨346, true, (2881/25000)⟩, ⟨268, true, (112577/1000000)⟩, ⟨234, true, (118419/1000000)⟩, ⟨29, true, (4767/40000)⟩, ⟨148, true, (168281/500000)⟩, ⟨146, true, (153969/500000)⟩, ⟨378, true, (308469/1000000)⟩, ⟨269, true, (308227/1000000)⟩, ⟨245, true, (315777/1000000)⟩, ⟨18, true, (365593/1000000)⟩, ⟨15, true, (302837/1000000)⟩, ⟨24, true, (311203/1000000)⟩, ⟨479, false, (7521/20000)⟩, ⟨127, false, (376479/1000000)⟩, ⟨347, false, (123369/200000)⟩, ⟨27, true, (5481/40000)⟩, ⟨268, false, (77147/200000)⟩, ⟨26, true, (125203/1000000)⟩, ⟨456, true, (129777/1000000)⟩, ⟨789, true, (160831/1000000)⟩, ⟨457, true, (27169/200000)⟩, ⟨17, true, (116837/1000000)⟩, ⟨169, false, (413257/1000000)⟩, ⟨469, false, (247689/500000)⟩, ⟨146, false, (481769/1000000)⟩, ⟨579, true, (116837/1000000)⟩, ⟨269, false, (240691/500000)⟩, ⟨126, false, (494991/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 23, 24, 25, 27, 28, 30, 31, 32, 34, 35, 38, 40, 42, 44, 45, 46, 47, 48, 49, 51, 52, 54, 58, 59, 66, 67, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [79, 9, 21, 67, 78, 64, 27], ⟨469, true, (67709/250000)⟩⟩, ⟨.polynomial 33, [80, 10, 22, 68, 79, 65, 38], ⟨127, true, (205831/1000000)⟩⟩, ⟨.polynomial 36, [89, 66, 26, 74, 45, 12, 48], ⟨67, true, (24321/200000)⟩⟩, ⟨.polynomial 85, [70, 8, 65, 2, 21, 63, 39], ⟨478, true, (34283/200000)⟩⟩, ⟨.polynomial 37, [84, 64, 23, 80, 83, 13, 30], ⟨126, true, (271073/1000000)⟩⟩, ⟨.polynomial 37, [85, 65, 24, 81, 84, 14, 46], ⟨479, true, (205937/1000000)⟩⟩, ⟨.polynomial 86, [91, 14, 45], ⟨59, true, (305341/1000000)⟩⟩, ⟨.polynomial 42, [4, 90, 68], ⟨78, true, (61521/200000)⟩⟩]
def state17 : List Endpoint := [⟨78, true, (61521/200000)⟩, ⟨59, true, (305341/1000000)⟩, ⟨479, true, (205937/1000000)⟩, ⟨126, true, (271073/1000000)⟩, ⟨478, true, (34283/200000)⟩, ⟨67, true, (24321/200000)⟩, ⟨127, true, (205831/1000000)⟩, ⟨469, true, (67709/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 43, [5, 16, 68], ⟨69, true, (310109/1000000)⟩⟩, ⟨.polynomial 44, [9, 85, 79], ⟨239, true, (358447/1000000)⟩⟩, ⟨.polynomial 87, [62, 86, 4], ⟨247, false, (288779/500000)⟩⟩, ⟨.polynomial 49, [12, 87, 50], ⟨259, true, (43959/125000)⟩⟩, ⟨.polynomial 50, [24, 27, 73], ⟨278, true, (13317/40000)⟩⟩, ⟨.polynomial 51, [25, 89, 73], ⟨269, true, (78337/250000)⟩⟩, ⟨.polynomial 53, [81, 25, 78], ⟨146, true, (313231/1000000)⟩⟩, ⟨.polynomial 54, [82, 11, 77], ⟨148, true, (71483/200000)⟩⟩]
def state18 : List Endpoint := [⟨148, true, (71483/200000)⟩, ⟨146, true, (313231/1000000)⟩, ⟨269, true, (78337/250000)⟩, ⟨278, true, (13317/40000)⟩, ⟨259, true, (43959/125000)⟩, ⟨247, false, (288779/500000)⟩, ⟨239, true, (358447/1000000)⟩, ⟨69, true, (310109/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 88, [80, 25, 76], ⟨169, true, (140081/500000)⟩⟩, ⟨.polynomial 56, [0, 57], ⟨129, true, (148329/1000000)⟩⟩, ⟨.polynomial 57, [1, 56], ⟨149, true, (148223/1000000)⟩⟩, ⟨.polynomial 58, [43], ⟨13, true, (302837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [79, 34, 106, 23, 105, 22, 54], ⟨567, true, (55699/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [79, 88, 56, 25, 14, 89, 86], ⟨579, true, (4769/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [78, 88, 57, 107, 47, 44, 102], ⟨247, true, (365953/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [79, 89, 58, 108, 109, 55, 8], ⟨467, true, (130543/1000000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (130543/1000000)⟩, ⟨247, true, (365953/1000000)⟩, ⟨579, true, (4769/40000)⟩, ⟨567, true, (55699/500000)⟩, ⟨13, true, (302837/1000000)⟩, ⟨149, true, (148223/1000000)⟩, ⟨129, true, (148329/1000000)⟩, ⟨169, true, (140081/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [79, 2, 32, 109, 55, 101, 10], ⟨267, true, (64933/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [79, 30, 16, 108, 114, 106, 15], ⟨236, true, (24233/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [80, 59, 34, 18, 115, 107, 16], ⟨237, true, (93079/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,4, true⟩, [80, 12, 22, 106, 80], ⟨246, false, (292191/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [81, 13, 23, 107, 81], ⟨126, false, (58783/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [82, 14, 24, 108, 81, 11], ⟨269, false, (18181/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [83, 15, 25, 109, 46, 104], ⟨346, true, (23191/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [84, 98, 29, 8, 19, 99, 96], ⟨579, true, (60223/500000)⟩⟩]
def state20 : List Endpoint := [⟨579, true, (60223/500000)⟩, ⟨346, true, (23191/200000)⟩, ⟨269, false, (18181/40000)⟩, ⟨126, false, (58783/125000)⟩, ⟨246, false, (292191/1000000)⟩, ⟨237, true, (93079/500000)⟩, ⟨236, true, (24233/200000)⟩, ⟨267, true, (64933/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨579, true, (60223/500000)⟩, ⟨346, true, (23191/200000)⟩, ⟨269, false, (18181/40000)⟩, ⟨126, false, (58783/125000)⟩, ⟨246, false, (292191/1000000)⟩, ⟨237, true, (93079/500000)⟩, ⟨236, true, (24233/200000)⟩, ⟨267, true, (64933/500000)⟩, ⟨467, true, (130543/1000000)⟩, ⟨247, true, (365953/1000000)⟩, ⟨567, true, (55699/500000)⟩, ⟨13, true, (302837/1000000)⟩, ⟨149, true, (148223/1000000)⟩, ⟨129, true, (148329/1000000)⟩, ⟨148, true, (71483/200000)⟩, ⟨146, true, (313231/1000000)⟩, ⟨269, true, (78337/250000)⟩, ⟨278, true, (13317/40000)⟩, ⟨247, false, (288779/500000)⟩, ⟨78, true, (61521/200000)⟩, ⟨479, true, (205937/1000000)⟩, ⟨126, true, (271073/1000000)⟩, ⟨127, true, (205831/1000000)⟩, ⟨469, true, (67709/250000)⟩, ⟨257, true, (28367/200000)⟩, ⟨36, true, (120527/1000000)⟩, ⟨47, true, (37683/250000)⟩, ⟨689, true, (154307/1000000)⟩, ⟨568, true, (21643/200000)⟩, ⟨136, true, (154163/1000000)⟩, ⟨179, true, (47081/500000)⟩, ⟨248, true, (119107/1000000)⟩, ⟨29, true, (4767/40000)⟩, ⟨378, true, (308469/1000000)⟩, ⟨245, true, (315777/1000000)⟩, ⟨18, true, (365593/1000000)⟩, ⟨24, true, (311203/1000000)⟩, ⟨347, false, (123369/200000)⟩, ⟨27, true, (5481/40000)⟩, ⟨268, false, (77147/200000)⟩, ⟨456, true, (129777/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨258, false, (10402022333/12600200000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 24, 26, 27, 30, 31, 33, 35, 36, 37, 38, 39, 41, 45, 49, 52, 54, 55, 57, 60, 61, 62, 64, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 8, 7, 75, 77, 69, 33], ⟨368, true, (25539/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [51, 24, 17, 76, 32, 72], ⟨268, true, (116217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [52, 25, 18, 77, 53, 14], ⟨146, false, (454419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [53, 26, 19, 78, 53], ⟨469, false, (470147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [54, 27, 20, 79, 53, 45, 65], ⟨156, false, (544017/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [55, 28, 21, 80, 52, 47], ⟨169, false, (16527/40000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,7, true⟩, [54, 34, 4, 79, 44, 87, 25], ⟨67, true, (61473/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [9, 63, 79, 14, 46, 53], ⟨278, false, (298371/500000)⟩⟩]
def state21 : List Endpoint := [⟨278, false, (298371/500000)⟩, ⟨67, true, (61473/500000)⟩, ⟨169, false, (16527/40000)⟩, ⟨156, false, (544017/1000000)⟩, ⟨469, false, (470147/1000000)⟩, ⟨146, false, (454419/1000000)⟩, ⟨268, true, (116217/1000000)⟩, ⟨368, true, (25539/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [10, 64, 80, 15, 42, 48, 72], ⟨457, true, (146107/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [11, 65, 81, 16, 84, 5], ⟨467, false, (129363/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [12, 66, 82, 17, 81, 37], ⟨789, true, (173571/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [3, 68, 9, 18, 45, 2, 76], ⟨456, true, (138061/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [58, 1, 84, 29, 96, 47, 92], ⟨17, true, (121923/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,9, true⟩, [59, 2, 85, 30, 45, 91], ⟨79, true, (24309/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [51, 22, 82, 15, 99, 50, 52], ⟨26, true, (134173/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [58, 72, 14, 83, 26, 2, 50], ⟨16, true, (6159/31250)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (6159/31250)⟩, ⟨26, true, (134173/1000000)⟩, ⟨79, true, (24309/250000)⟩, ⟨17, true, (121923/1000000)⟩, ⟨456, true, (138061/1000000)⟩, ⟨789, true, (173571/1000000)⟩, ⟨467, false, (129363/500000)⟩, ⟨457, true, (146107/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,8, true⟩, [59, 73, 15, 84, 93, 8], ⟨268, false, (11531/31250)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [60, 74, 16, 85, 54, 86], ⟨346, false, (381977/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [15, 78, 26, 81, 54, 102, 3], ⟨27, true, (146083/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, true⟩, [16, 79, 27, 82, 70, 23], ⟨247, false, (144383/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [17, 80, 28, 83, 95, 23], ⟨267, false, (129373/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [18, 81, 29, 84, 66, 3], ⟨347, false, (148977/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [19, 82, 30, 85, 92, 51], ⟨137, true, (86791/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [18, 83, 33, 85, 106, 34, 48], ⟨37, true, (228889/1000000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (228889/1000000)⟩, ⟨137, true, (86791/500000)⟩, ⟨347, false, (148977/250000)⟩, ⟨267, false, (129373/500000)⟩, ⟨247, false, (144383/250000)⟩, ⟨27, true, (146083/1000000)⟩, ⟨346, false, (381977/1000000)⟩, ⟨268, false, (11531/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [18, 80, 54, 84, 27, 71], ⟨127, false, (18143/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [19, 81, 55, 85, 46, 41], ⟨267, true, (26309/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [20, 82, 56, 86, 41, 49], ⟨467, true, (26293/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [21, 83, 57, 87, 69, 23], ⟨479, false, (181077/500000)⟩⟩, ⟨.polynomial 60, [13, 110, 103], ⟨24, true, (320173/1000000)⟩⟩, ⟨.polynomial 89, [55, 16, 92], ⟨14, true, (73131/200000)⟩⟩, ⟨.polynomial 90, [56, 16, 50], ⟨49, true, (90781/200000)⟩⟩, ⟨.polynomial 61, [112, 18, 93], ⟨15, true, (307923/1000000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (307923/1000000)⟩, ⟨49, true, (90781/200000)⟩, ⟨14, true, (73131/200000)⟩, ⟨24, true, (320173/1000000)⟩, ⟨479, false, (181077/500000)⟩, ⟨467, true, (26293/200000)⟩, ⟨267, true, (26309/200000)⟩, ⟨127, false, (18143/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 62, [16, 111, 91], ⟨18, true, (23943/62500)⟩⟩, ⟨.polynomial 91, [26, 19, 89], ⟨69, true, (156591/500000)⟩⟩, ⟨.polynomial 63, [39, 106, 100], ⟨239, true, (186079/500000)⟩⟩, ⟨.polynomial 64, [110, 108, 23], ⟨245, true, (324061/1000000)⟩⟩, ⟨.polynomial 92, [60, 108, 36], ⟨259, true, (355281/1000000)⟩⟩, ⟨.polynomial 65, [11, 109, 93], ⟨269, true, (63509/200000)⟩⟩, ⟨.polynomial 93, [12, 36, 95], ⟨278, true, (170381/500000)⟩⟩, ⟨.polynomial 66, [40, 106, 62], ⟨349, true, (479791/1000000)⟩⟩]
def state25 : List Endpoint := [⟨349, true, (479791/1000000)⟩, ⟨278, true, (170381/500000)⟩, ⟨269, true, (63509/200000)⟩, ⟨259, true, (355281/1000000)⟩, ⟨245, true, (324061/1000000)⟩, ⟨239, true, (186079/500000)⟩, ⟨69, true, (156591/500000)⟩, ⟨18, true, (23943/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨349, true, (479791/1000000)⟩, ⟨278, true, (170381/500000)⟩, ⟨269, true, (63509/200000)⟩, ⟨259, true, (355281/1000000)⟩, ⟨245, true, (324061/1000000)⟩, ⟨239, true, (186079/500000)⟩, ⟨69, true, (156591/500000)⟩, ⟨18, true, (23943/62500)⟩, ⟨15, true, (307923/1000000)⟩, ⟨49, true, (90781/200000)⟩, ⟨14, true, (73131/200000)⟩, ⟨24, true, (320173/1000000)⟩, ⟨479, false, (181077/500000)⟩, ⟨467, true, (26293/200000)⟩, ⟨127, false, (18143/50000)⟩, ⟨37, true, (228889/1000000)⟩, ⟨137, true, (86791/500000)⟩, ⟨347, false, (148977/250000)⟩, ⟨267, false, (129373/500000)⟩, ⟨247, false, (144383/250000)⟩, ⟨27, true, (146083/1000000)⟩, ⟨268, false, (11531/31250)⟩, ⟨26, true, (134173/1000000)⟩, ⟨17, true, (121923/1000000)⟩, ⟨456, true, (138061/1000000)⟩, ⟨467, false, (129363/500000)⟩, ⟨457, true, (146107/1000000)⟩, ⟨169, false, (16527/40000)⟩, ⟨469, false, (470147/1000000)⟩, ⟨146, false, (454419/1000000)⟩, ⟨368, true, (25539/200000)⟩, ⟨579, true, (60223/500000)⟩, ⟨269, false, (18181/40000)⟩, ⟨126, false, (58783/125000)⟩, ⟨236, true, (24233/200000)⟩, ⟨247, true, (365953/1000000)⟩, ⟨567, true, (55699/500000)⟩, ⟨13, true, (302837/1000000)⟩, ⟨149, true, (148223/1000000)⟩, ⟨129, true, (148329/1000000)⟩, ⟨148, true, (71483/200000)⟩, ⟨479, true, (205937/1000000)⟩, ⟨126, true, (271073/1000000)⟩, ⟨127, true, (205831/1000000)⟩, ⟨469, true, (67709/250000)⟩, ⟨689, true, (154307/1000000)⟩, ⟨136, true, (154163/1000000)⟩, ⟨248, true, (119107/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 30, 31, 34, 36, 37, 39, 40, 42, 43, 46, 49, 50, 51, 52, 53, 54, 60, 61, 62, 63, 67, 69, 71, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 94, [46, 30, 65], ⟨138, true, (187429/500000)⟩⟩, ⟨.polynomial 67, [74, 31, 64], ⟨378, true, (62739/200000)⟩⟩, ⟨.polynomial 95, [32, 74, 47], ⟨389, true, (187501/500000)⟩⟩, ⟨.polynomial 68, [71, 16, 69], ⟨146, true, (63493/200000)⟩⟩, ⟨.polynomial 4, [15, 43, 93, 83, 61], ⟨29, true, (127819/1000000)⟩⟩, ⟨.polynomial 72, [87, 84, 10, 52, 58], ⟨234, true, (124209/1000000)⟩⟩, ⟨.polynomial 6, [86, 82, 53, 8, 62], ⟨268, true, (116787/1000000)⟩⟩, ⟨.polynomial 73, [18, 76, 16, 11, 63], ⟨45, true, (201791/1000000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (201791/1000000)⟩, ⟨268, true, (116787/1000000)⟩, ⟨234, true, (124209/1000000)⟩, ⟨29, true, (127819/1000000)⟩, ⟨146, true, (63493/200000)⟩, ⟨389, true, (187501/500000)⟩, ⟨378, true, (62739/200000)⟩, ⟨138, true, (187429/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [2, 4, 88, 83, 65], ⟨346, true, (3707/31250)⟩⟩, ⟨.polynomial 9, [3, 49, 90, 83, 61], ⟨248, true, (62143/500000)⟩⟩, ⟨.polynomial 96, [14, 48, 91, 79, 66], ⟨145, true, (64219/500000)⟩⟩, ⟨.polynomial 74, [53, 73, 13, 77, 38], ⟨267, true, (132489/1000000)⟩⟩, ⟨.polynomial 97, [5, 74, 14, 75, 30], ⟨689, true, (15611/100000)⟩⟩, ⟨.polynomial 75, [9, 75, 57, 79, 40], ⟨467, true, (66209/500000)⟩⟩, ⟨.polynomial 98, [49, 78, 15, 82, 28], ⟨478, true, (181129/1000000)⟩⟩, ⟨.polynomial 99, [83, 77, 56, 81, 40], ⟨179, true, (107453/1000000)⟩⟩]
def state27 : List Endpoint := [⟨179, true, (107453/1000000)⟩, ⟨478, true, (181129/1000000)⟩, ⟨467, true, (66209/500000)⟩, ⟨689, true, (15611/100000)⟩, ⟨267, true, (132489/1000000)⟩, ⟨145, true, (64219/500000)⟩, ⟨248, true, (62143/500000)⟩, ⟨346, true, (3707/31250)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 19, [93, 3, 92, 78, 48], ⟨789, true, (8697/50000)⟩⟩, ⟨.polynomial 100, [99, 23, 14, 39, 22, 101, 70], ⟨36, true, (65061/500000)⟩⟩, ⟨.polynomial 79, [84, 12, 91, 99, 34, 98, 37], ⟨136, true, (39927/250000)⟩⟩, ⟨.polynomial 80, [82, 98, 2, 99, 81, 9, 38], ⟨689, true, (79889/500000)⟩⟩, ⟨.polynomial 101, [60, 54, 19, 100, 94, 62, 72], ⟨268, true, (14743/125000)⟩⟩, ⟨.polynomial 81, [13, 37, 47, 58, 107, 96, 72], ⟨47, true, (2051/12500)⟩⟩, ⟨.polynomial 82, [110, 63, 108, 22, 37, 91, 82], ⟨357, true, (13347/62500)⟩⟩, ⟨.polynomial 83, [34, 54, 102, 109, 18, 49, 83], ⟨257, true, (29503/200000)⟩⟩]
def state28 : List Endpoint := [⟨257, true, (29503/200000)⟩, ⟨357, true, (13347/62500)⟩, ⟨47, true, (2051/12500)⟩, ⟨268, true, (14743/125000)⟩, ⟨689, true, (79889/500000)⟩, ⟨136, true, (39927/250000)⟩, ⟨36, true, (65061/500000)⟩, ⟨789, true, (8697/50000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 102, [28, 8, 93, 67, 27, 92, 80], ⟨157, true, (1551/15625)⟩⟩, ⟨.polynomial 33, [105, 9, 27, 93, 104, 91, 39], ⟨469, true, (71699/250000)⟩⟩, ⟨.polynomial 33, [106, 10, 28, 94, 105, 92, 54], ⟨127, true, (221349/1000000)⟩⟩, ⟨.polynomial 36, [115, 93, 35, 100, 64, 63, 78], ⟨67, true, (32009/250000)⟩⟩, ⟨.polynomial 103, [39, 12, 38, 105, 117, 69, 85], ⟨79, true, (99899/1000000)⟩⟩, ⟨.polynomial 37, [110, 91, 25, 106, 109, 13, 41], ⟨126, true, (143667/500000)⟩⟩, ⟨.polynomial 37, [111, 92, 26, 107, 110, 14, 63], ⟨479, true, (110639/500000)⟩⟩, ⟨.polynomial 39, [9, 54, 99], ⟨14, true, (379003/1000000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (379003/1000000)⟩, ⟨479, true, (110639/500000)⟩, ⟨126, true, (143667/500000)⟩, ⟨79, true, (99899/1000000)⟩, ⟨67, true, (32009/250000)⟩, ⟨127, true, (221349/1000000)⟩, ⟨469, true, (71699/250000)⟩, ⟨157, true, (1551/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨14, true, (379003/1000000)⟩, ⟨479, true, (110639/500000)⟩, ⟨126, true, (143667/500000)⟩, ⟨79, true, (99899/1000000)⟩, ⟨67, true, (32009/250000)⟩, ⟨127, true, (221349/1000000)⟩, ⟨469, true, (71699/250000)⟩, ⟨157, true, (1551/15625)⟩, ⟨257, true, (29503/200000)⟩, ⟨357, true, (13347/62500)⟩, ⟨47, true, (2051/12500)⟩, ⟨268, true, (14743/125000)⟩, ⟨689, true, (79889/500000)⟩, ⟨136, true, (39927/250000)⟩, ⟨36, true, (65061/500000)⟩, ⟨789, true, (8697/50000)⟩, ⟨179, true, (107453/1000000)⟩, ⟨478, true, (181129/1000000)⟩, ⟨467, true, (66209/500000)⟩, ⟨267, true, (132489/1000000)⟩, ⟨145, true, (64219/500000)⟩, ⟨248, true, (62143/500000)⟩, ⟨346, true, (3707/31250)⟩, ⟨234, true, (124209/1000000)⟩, ⟨146, true, (63493/200000)⟩, ⟨378, true, (62739/200000)⟩, ⟨245, true, (324061/1000000)⟩, ⟨239, true, (186079/500000)⟩, ⟨18, true, (23943/62500)⟩, ⟨24, true, (320173/1000000)⟩, ⟨347, false, (148977/250000)⟩, ⟨27, true, (146083/1000000)⟩, ⟨268, false, (11531/31250)⟩, ⟨17, true, (121923/1000000)⟩, ⟨456, true, (138061/1000000)⟩, ⟨457, true, (146107/1000000)⟩, ⟨146, false, (454419/1000000)⟩, ⟨579, true, (60223/500000)⟩, ⟨269, false, (18181/40000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨378, false, (105064769013/200000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨125, false, (6525815931/7875125000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 28, 30, 36, 37, 39, 43, 49, 52, 53, 55, 56, 58, 61, 63, 64, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [10, 3, 1], ⟨49, true, (485257/1000000)⟩⟩, ⟨.polynomial 104, [75, 34, 8], ⟨15, true, (314187/1000000)⟩⟩, ⟨.polynomial 42, [6, 74, 55], ⟨78, true, (78509/250000)⟩⟩, ⟨.polynomial 43, [7, 6, 55], ⟨69, true, (64187/200000)⟩⟩, ⟨.polynomial 46, [73, 6, 28], ⟨124, true, (697799/1000000)⟩⟩, ⟨.polynomial 47, [52, 10, 63], ⟨247, false, (281073/500000)⟩⟩, ⟨.polynomial 105, [14, 11, 13], ⟨125, true, (14629/31250)⟩⟩, ⟨.polynomial 49, [15, 74, 44], ⟨259, true, (360961/1000000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (360961/1000000)⟩, ⟨125, true, (14629/31250)⟩, ⟨247, false, (281073/500000)⟩, ⟨124, true, (697799/1000000)⟩, ⟨69, true, (64187/200000)⟩, ⟨78, true, (78509/250000)⟩, ⟨15, true, (314187/1000000)⟩, ⟨49, true, (485257/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 50, [27, 19, 61], ⟨278, true, (343433/1000000)⟩⟩, ⟨.polynomial 51, [28, 76, 61], ⟨269, true, (318489/1000000)⟩⟩, ⟨.polynomial 53, [68, 28, 66], ⟨146, true, (159209/500000)⟩⟩, ⟨.polynomial 54, [69, 28, 65], ⟨148, true, (367129/1000000)⟩⟩, ⟨.polynomial 88, [68, 28, 64], ⟨169, true, (293453/1000000)⟩⟩, ⟨.polynomial 56, [0, 51], ⟨129, true, (16307/100000)⟩⟩, ⟨.polynomial 57, [1, 50], ⟨149, true, (1631/10000)⟩⟩, ⟨.polynomial 58, [13], ⟨13, true, (314187/1000000)⟩⟩]
def state31 : List Endpoint := [⟨13, true, (314187/1000000)⟩, ⟨149, true, (1631/10000)⟩, ⟨129, true, (16307/100000)⟩, ⟨169, true, (293453/1000000)⟩, ⟨148, true, (367129/1000000)⟩, ⟨146, true, (159209/500000)⟩, ⟨269, true, (318489/1000000)⟩, ⟨278, true, (343433/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [36], ⟨134, false, (435781/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [68, 39, 92, 31, 91, 26, 52], ⟨567, true, (28749/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [67, 25, 51, 92, 47, 44, 13], ⟨247, true, (374103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [68, 26, 52, 93, 94, 53, 8], ⟨467, true, (4159/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [68, 32, 16, 92, 98, 90, 47], ⟨236, true, (122619/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [69, 36, 24, 18, 99, 91, 48], ⟨237, true, (96509/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [69, 11, 24, 91, 69], ⟨126, false, (465077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [70, 12, 25, 92, 69, 9], ⟨269, false, (223887/500000)⟩⟩]
def state32 : List Endpoint := [⟨269, false, (223887/500000)⟩, ⟨126, false, (465077/1000000)⟩, ⟨237, true, (96509/500000)⟩, ⟨236, true, (122619/1000000)⟩, ⟨467, true, (4159/31250)⟩, ⟨247, true, (374103/1000000)⟩, ⟨567, true, (28749/250000)⟩, ⟨134, false, (435781/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [71, 13, 26, 93, 47, 89], ⟨346, true, (118759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [72, 83, 30, 6, 17, 84, 82], ⟨579, true, (121431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 6, 45, 95, 96, 90, 51], ⟨368, true, (129511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [73, 33, 17, 96, 48, 93], ⟨268, true, (118797/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [74, 34, 18, 97, 75, 13], ⟨146, false, (4477/10000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [75, 35, 19, 98, 75], ⟨469, false, (232503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,1, true⟩, [76, 36, 20, 99, 75, 69, 87], ⟨156, false, (67619/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [77, 37, 21, 100, 75, 71], ⟨169, false, (206579/500000)⟩⟩]
def state33 : List Endpoint := [⟨169, false, (206579/500000)⟩, ⟨156, false, (67619/125000)⟩, ⟨469, false, (232503/500000)⟩, ⟨146, false, (4477/10000)⟩, ⟨268, true, (118797/1000000)⟩, ⟨368, true, (129511/1000000)⟩, ⟨579, true, (121431/1000000)⟩, ⟨346, true, (118759/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [8, 84, 99, 51, 64, 75], ⟨278, false, (589047/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 85, 100, 52, 59, 67, 92], ⟨457, true, (37587/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 86, 101, 53, 100, 46], ⟨789, true, (44331/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 88, 7, 54, 61, 1, 95], ⟨456, true, (70523/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [79, 1, 103, 27, 113, 64, 109], ⟨17, true, (123779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [67, 17, 100, 12, 115, 66, 68], ⟨26, true, (17379/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [68, 18, 101, 13, 22, 38, 1], ⟨16, true, (41227/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 3,4, true⟩, [80, 92, 12, 102, 69, 103], ⟨346, false, (368453/1000000)⟩⟩]
def state34 : List Endpoint := [⟨346, false, (368453/1000000)⟩, ⟨16, true, (41227/200000)⟩, ⟨26, true, (17379/125000)⟩, ⟨17, true, (123779/1000000)⟩, ⟨456, true, (70523/500000)⟩, ⟨789, true, (44331/250000)⟩, ⟨457, true, (37587/250000)⟩, ⟨278, false, (589047/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨346, false, (368453/1000000)⟩, ⟨16, true, (41227/200000)⟩, ⟨26, true, (17379/125000)⟩, ⟨17, true, (123779/1000000)⟩, ⟨456, true, (70523/500000)⟩, ⟨457, true, (37587/250000)⟩, ⟨278, false, (589047/1000000)⟩, ⟨169, false, (206579/500000)⟩, ⟨156, false, (67619/125000)⟩, ⟨469, false, (232503/500000)⟩, ⟨146, false, (4477/10000)⟩, ⟨268, true, (118797/1000000)⟩, ⟨368, true, (129511/1000000)⟩, ⟨579, true, (121431/1000000)⟩, ⟨346, true, (118759/1000000)⟩, ⟨269, false, (223887/500000)⟩, ⟨126, false, (465077/1000000)⟩, ⟨237, true, (96509/500000)⟩, ⟨236, true, (122619/1000000)⟩, ⟨467, true, (4159/31250)⟩, ⟨247, true, (374103/1000000)⟩, ⟨567, true, (28749/250000)⟩, ⟨134, false, (435781/500000)⟩, ⟨13, true, (314187/1000000)⟩, ⟨149, true, (1631/10000)⟩, ⟨148, true, (367129/1000000)⟩, ⟨146, true, (159209/500000)⟩, ⟨269, true, (318489/1000000)⟩, ⟨125, true, (14629/31250)⟩, ⟨247, false, (281073/500000)⟩, ⟨69, true, (64187/200000)⟩, ⟨49, true, (485257/1000000)⟩, ⟨479, true, (110639/500000)⟩, ⟨126, true, (143667/500000)⟩, ⟨127, true, (221349/1000000)⟩, ⟨469, true, (71699/250000)⟩, ⟨157, true, (1551/15625)⟩, ⟨257, true, (29503/200000)⟩, ⟨47, true, (2051/12500)⟩, ⟨689, true, (79889/500000)⟩, ⟨136, true, (39927/250000)⟩, ⟨36, true, (65061/500000)⟩, ⟨179, true, (107453/1000000)⟩, ⟨248, true, (62143/500000)⟩, ⟨24, true, (320173/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 33, 34, 36, 39, 41, 42, 45, 46, 47, 48, 50, 52, 53, 54, 56, 61, 69, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 60, 19, 62, 44, 81, 2], ⟨27, true, (18719/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [11, 61, 20, 63, 74, 17], ⟨267, false, (252539/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 62, 21, 64, 24, 2], ⟨347, false, (146501/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 63, 22, 65, 72, 43], ⟨137, true, (177339/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [12, 64, 25, 40, 84, 27, 45], ⟨37, true, (119517/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [12, 61, 47, 65, 21, 54], ⟨127, false, (90001/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [13, 62, 48, 66, 39, 33], ⟨267, true, (8523/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [14, 63, 49, 67, 33, 42], ⟨467, true, (13623/100000)⟩⟩]
def state35 : List Endpoint := [⟨467, true, (13623/100000)⟩, ⟨267, true, (8523/62500)⟩, ⟨127, false, (90001/250000)⟩, ⟨37, true, (119517/500000)⟩, ⟨137, true, (177339/1000000)⟩, ⟨347, false, (146501/250000)⟩, ⟨267, false, (252539/1000000)⟩, ⟨27, true, (18719/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [15, 64, 50, 68, 54, 17], ⟨479, false, (359323/1000000)⟩⟩, ⟨.polynomial 60, [11, 88, 82], ⟨24, true, (40629/125000)⟩⟩, ⟨.polynomial 89, [48, 13, 72], ⟨14, true, (380859/1000000)⟩⟩, ⟨.polynomial 61, [89, 14, 47], ⟨15, true, (316043/1000000)⟩⟩, ⟨.polynomial 62, [13, 88, 71], ⟨18, true, (78427/200000)⟩⟩, ⟨.polynomial 63, [30, 84, 78], ⟨239, true, (189509/500000)⟩⟩, ⟨.polynomial 64, [87, 86, 18], ⟨245, true, (163523/500000)⟩⟩, ⟨.polynomial 0, [88, 48, 41], ⟨124, true, (10918/15625)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (10918/15625)⟩, ⟨245, true, (163523/500000)⟩, ⟨239, true, (189509/500000)⟩, ⟨18, true, (78427/200000)⟩, ⟨15, true, (316043/1000000)⟩, ⟨14, true, (380859/1000000)⟩, ⟨24, true, (40629/125000)⟩, ⟨479, false, (359323/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 1, [89, 43, 51], ⟨249, true, (139657/200000)⟩⟩, ⟨.polynomial 92, [54, 88, 30], ⟨259, true, (180973/500000)⟩⟩, ⟨.polynomial 65, [11, 89, 74], ⟨269, true, (5037/15625)⟩⟩, ⟨.polynomial 93, [12, 30, 76], ⟨278, true, (69633/200000)⟩⟩, ⟨.polynomial 66, [34, 86, 55], ⟨349, true, (99711/200000)⟩⟩, ⟨.polynomial 94, [61, 33, 80], ⟨138, true, (382219/1000000)⟩⟩, ⟨.polynomial 67, [89, 34, 79], ⟨378, true, (315511/1000000)⟩⟩, ⟨.polynomial 95, [35, 89, 62], ⟨389, true, (382289/1000000)⟩⟩]
def state37 : List Endpoint := [⟨389, true, (382289/1000000)⟩, ⟨378, true, (315511/1000000)⟩, ⟨138, true, (382219/1000000)⟩, ⟨349, true, (99711/200000)⟩, ⟨278, true, (69633/200000)⟩, ⟨269, true, (5037/15625)⟩, ⟨259, true, (180973/500000)⟩, ⟨249, true, (139657/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 68, [86, 16, 84], ⟨146, true, (32223/100000)⟩⟩, ⟨.polynomial 106, [15, 53, 106, 10, 76], ⟨25, true, (208297/1000000)⟩⟩, ⟨.polynomial 72, [100, 9, 12, 69, 74], ⟨234, true, (25567/200000)⟩⟩, ⟨.polynomial 6, [100, 97, 70, 8, 77], ⟨268, true, (29837/250000)⟩⟩, ⟨.polynomial 73, [18, 91, 59, 13, 78], ⟨45, true, (215551/1000000)⟩⟩, ⟨.polynomial 8, [2, 4, 102, 98, 80], ⟨346, true, (120633/1000000)⟩⟩, ⟨.polynomial 9, [3, 55, 14, 98, 52], ⟨248, true, (16051/125000)⟩⟩, ⟨.polynomial 96, [16, 55, 15, 94, 81], ⟨145, true, (67499/500000)⟩⟩]
def state38 : List Endpoint := [⟨145, true, (67499/500000)⟩, ⟨248, true, (16051/125000)⟩, ⟨346, true, (120633/1000000)⟩, ⟨45, true, (215551/1000000)⟩, ⟨268, true, (29837/250000)⟩, ⟨234, true, (25567/200000)⟩, ⟨25, true, (208297/1000000)⟩, ⟨146, true, (32223/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 74, [65, 88, 13, 92, 39], ⟨267, true, (137241/1000000)⟩⟩, ⟨.polynomial 97, [5, 89, 14, 90, 31], ⟨689, true, (81333/500000)⟩⟩, ⟨.polynomial 75, [9, 90, 69, 94, 41], ⟨467, true, (137089/1000000)⟩⟩, ⟨.polynomial 98, [55, 93, 15, 97, 29], ⟨478, true, (186583/1000000)⟩⟩, ⟨.polynomial 77, [70, 92, 107, 96, 34], ⟨179, true, (57881/500000)⟩⟩, ⟨.polynomial 19, [108, 3, 107, 93, 52], ⟨789, true, (44481/250000)⟩⟩, ⟨.polynomial 100, [112, 68, 14, 40, 24, 114, 86], ⟨36, true, (134907/1000000)⟩⟩, ⟨.polynomial 79, [99, 12, 106, 23, 35, 112, 68], ⟨136, true, (83043/500000)⟩⟩]
def state39 : List Endpoint := [⟨136, true, (83043/500000)⟩, ⟨36, true, (134907/1000000)⟩, ⟨789, true, (44481/250000)⟩, ⟨179, true, (57881/500000)⟩, ⟨478, true, (186583/1000000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨689, true, (81333/500000)⟩, ⟨267, true, (137241/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨136, true, (83043/500000)⟩, ⟨36, true, (134907/1000000)⟩, ⟨789, true, (44481/250000)⟩, ⟨179, true, (57881/500000)⟩, ⟨478, true, (186583/1000000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨267, true, (137241/1000000)⟩, ⟨145, true, (67499/500000)⟩, ⟨248, true, (16051/125000)⟩, ⟨346, true, (120633/1000000)⟩, ⟨45, true, (215551/1000000)⟩, ⟨234, true, (25567/200000)⟩, ⟨25, true, (208297/1000000)⟩, ⟨146, true, (32223/100000)⟩, ⟨378, true, (315511/1000000)⟩, ⟨138, true, (382219/1000000)⟩, ⟨349, true, (99711/200000)⟩, ⟨269, true, (5037/15625)⟩, ⟨259, true, (180973/500000)⟩, ⟨249, true, (139657/200000)⟩, ⟨124, true, (10918/15625)⟩, ⟨245, true, (163523/500000)⟩, ⟨239, true, (189509/500000)⟩, ⟨18, true, (78427/200000)⟩, ⟨15, true, (316043/1000000)⟩, ⟨14, true, (380859/1000000)⟩, ⟨24, true, (40629/125000)⟩, ⟨479, false, (359323/1000000)⟩, ⟨127, false, (90001/250000)⟩, ⟨37, true, (119517/500000)⟩, ⟨137, true, (177339/1000000)⟩, ⟨347, false, (146501/250000)⟩, ⟨27, true, (18719/125000)⟩, ⟨17, true, (123779/1000000)⟩, ⟨456, true, (70523/500000)⟩, ⟨457, true, (37587/250000)⟩, ⟨278, false, (589047/1000000)⟩, ⟨469, false, (232503/500000)⟩, ⟨146, false, (4477/10000)⟩, ⟨579, true, (121431/1000000)⟩, ⟨269, false, (223887/500000)⟩, ⟨126, false, (465077/1000000)⟩, ⟨236, true, (122619/1000000)⟩, ⟨567, true, (28749/250000)⟩, ⟨134, false, (435781/500000)⟩, ⟨13, true, (314187/1000000)⟩, ⟨148, true, (367129/1000000)⟩, ⟨247, false, (281073/500000)⟩, ⟨479, true, (110639/500000)⟩, ⟨126, true, (143667/500000)⟩, ⟨127, true, (221349/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 39, 43, 44, 45, 46, 49, 50, 53, 55, 56, 58, 61, 62, 63, 65, 69, 72, 73, 74, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 80, [63, 19, 2, 79, 62, 8, 47], ⟨689, true, (166201/1000000)⟩⟩, ⟨.polynomial 101, [47, 43, 16, 80, 75, 50, 45], ⟨268, true, (24619/200000)⟩⟩, ⟨.polynomial 81, [12, 32, 37, 47, 86, 77, 55], ⟨47, true, (85571/500000)⟩⟩, ⟨.polynomial 107, [15, 51, 87, 22, 35, 72, 63], ⟨257, true, (30273/200000)⟩⟩, ⟨.polynomial 82, [90, 52, 88, 20, 33, 73, 64], ⟨357, true, (226769/1000000)⟩⟩, ⟨.polynomial 102, [26, 8, 74, 55, 23, 73, 61], ⟨157, true, (26271/250000)⟩⟩, ⟨.polynomial 33, [85, 9, 23, 74, 25, 72, 34], ⟨469, true, (29357/100000)⟩⟩, ⟨.polynomial 33, [86, 10, 24, 75, 26, 73, 44], ⟨127, true, (2841/12500)⟩⟩]
def state40 : List Endpoint := [⟨127, true, (2841/12500)⟩, ⟨469, true, (29357/100000)⟩, ⟨157, true, (26271/250000)⟩, ⟨357, true, (226769/1000000)⟩, ⟨257, true, (30273/200000)⟩, ⟨47, true, (85571/500000)⟩, ⟨268, true, (24619/200000)⟩, ⟨689, true, (166201/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 36, [94, 74, 32, 81, 53, 51, 61], ⟨67, true, (13163/100000)⟩⟩, ⟨.polynomial 103, [35, 12, 34, 86, 96, 57, 66], ⟨79, true, (106817/1000000)⟩⟩, ⟨.polynomial 37, [30, 72, 23, 87, 89, 13, 37], ⟨126, true, (73553/250000)⟩⟩, ⟨.polynomial 37, [31, 73, 24, 88, 90, 14, 52], ⟨479, true, (227311/1000000)⟩⟩, ⟨.polynomial 108, [41, 2, 83], ⟨39, true, (438851/1000000)⟩⟩, ⟨.polynomial 39, [10, 46, 81], ⟨14, true, (387921/1000000)⟩⟩, ⟨.polynomial 40, [11, 4, 2], ⟨49, true, (50527/100000)⟩⟩, ⟨.polynomial 104, [99, 48, 9], ⟨15, true, (321863/1000000)⟩⟩]
def state41 : List Endpoint := [⟨15, true, (321863/1000000)⟩, ⟨49, true, (50527/100000)⟩, ⟨14, true, (387921/1000000)⟩, ⟨39, true, (438851/1000000)⟩, ⟨479, true, (227311/1000000)⟩, ⟨126, true, (73553/250000)⟩, ⟨79, true, (106817/1000000)⟩, ⟨67, true, (13163/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [7, 98, 79], ⟨78, true, (31763/100000)⟩⟩, ⟨.polynomial 43, [8, 7, 79], ⟨69, true, (331447/1000000)⟩⟩, ⟨.polynomial 46, [97, 7, 31], ⟨124, true, (354721/500000)⟩⟩, ⟨.polynomial 87, [75, 96, 7], ⟨247, false, (69523/125000)⟩⟩, ⟨.polynomial 105, [16, 12, 14], ⟨125, true, (483729/1000000)⟩⟩, ⟨.polynomial 49, [17, 98, 60], ⟨259, true, (91449/250000)⟩⟩, ⟨.polynomial 50, [28, 20, 85], ⟨278, true, (44167/125000)⟩⟩, ⟨.polynomial 50, [29, 59, 86], ⟨268, false, (179403/500000)⟩⟩]
def state42 : List Endpoint := [⟨268, false, (179403/500000)⟩, ⟨278, true, (44167/125000)⟩, ⟨259, true, (91449/250000)⟩, ⟨125, true, (483729/1000000)⟩, ⟨247, false, (69523/125000)⟩, ⟨124, true, (354721/500000)⟩, ⟨69, true, (331447/1000000)⟩, ⟨78, true, (31763/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 51, [30, 101, 86], ⟨269, true, (323241/1000000)⟩⟩, ⟨.polynomial 52, [56, 98, 30], ⟨346, false, (71183/200000)⟩⟩, ⟨.polynomial 53, [94, 31, 92], ⟨146, true, (323089/1000000)⟩⟩, ⟨.polynomial 54, [95, 31, 91], ⟨148, true, (372583/1000000)⟩⟩, ⟨.polynomial 88, [94, 31, 90], ⟨169, true, (150881/500000)⟩⟩, ⟨.polynomial 56, [0, 69], ⟨129, true, (84839/500000)⟩⟩, ⟨.polynomial 57, [1, 68], ⟨149, true, (1697/10000)⟩⟩, ⟨.polynomial 58, [15], ⟨13, true, (321863/1000000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (321863/1000000)⟩, ⟨149, true, (1697/10000)⟩, ⟨129, true, (84839/500000)⟩, ⟨169, true, (150881/500000)⟩, ⟨148, true, (372583/1000000)⟩, ⟨146, true, (323089/1000000)⟩, ⟨346, false, (71183/200000)⟩, ⟨269, true, (323241/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨13, true, (321863/1000000)⟩, ⟨149, true, (1697/10000)⟩, ⟨129, true, (84839/500000)⟩, ⟨148, true, (372583/1000000)⟩, ⟨146, true, (323089/1000000)⟩, ⟨346, false, (71183/200000)⟩, ⟨269, true, (323241/1000000)⟩, ⟨268, false, (179403/500000)⟩, ⟨278, true, (44167/125000)⟩, ⟨259, true, (91449/250000)⟩, ⟨125, true, (483729/1000000)⟩, ⟨247, false, (69523/125000)⟩, ⟨124, true, (354721/500000)⟩, ⟨69, true, (331447/1000000)⟩, ⟨78, true, (31763/100000)⟩, ⟨49, true, (50527/100000)⟩, ⟨14, true, (387921/1000000)⟩, ⟨39, true, (438851/1000000)⟩, ⟨479, true, (227311/1000000)⟩, ⟨126, true, (73553/250000)⟩, ⟨79, true, (106817/1000000)⟩, ⟨127, true, (2841/12500)⟩, ⟨469, true, (29357/100000)⟩, ⟨157, true, (26271/250000)⟩, ⟨357, true, (226769/1000000)⟩, ⟨257, true, (30273/200000)⟩, ⟨47, true, (85571/500000)⟩, ⟨268, true, (24619/200000)⟩, ⟨689, true, (166201/1000000)⟩, ⟨136, true, (83043/500000)⟩, ⟨36, true, (134907/1000000)⟩, ⟨789, true, (44481/250000)⟩, ⟨179, true, (57881/500000)⟩, ⟨467, true, (137089/1000000)⟩, ⟨267, true, (137241/1000000)⟩, ⟨145, true, (67499/500000)⟩, ⟨248, true, (16051/125000)⟩, ⟨346, true, (120633/1000000)⟩, ⟨234, true, (25567/200000)⟩, ⟨378, true, (315511/1000000)⟩, ⟨245, true, (163523/500000)⟩, ⟨239, true, (189509/500000)⟩, ⟨18, true, (78427/200000)⟩, ⟨24, true, (40629/125000)⟩, ⟨347, false, (146501/250000)⟩, ⟨27, true, (18719/125000)⟩, ⟨17, true, (123779/1000000)⟩, ⟨456, true, (70523/500000)⟩, ⟨457, true, (37587/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 46, 53, 54, 55, 58, 63, 64, 65, 66, 67, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [35], ⟨134, false, (432501/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [60, 38, 84, 31, 83, 25, 49], ⟨567, true, (117491/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [59, 25, 48, 84, 45, 42, 14], ⟨247, true, (379577/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [59, 31, 16, 83, 89, 81, 44], ⟨236, true, (123347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [60, 35, 24, 18, 90, 82, 45], ⟨237, true, (196649/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [60, 9, 24, 82, 60], ⟨126, false, (230203/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [61, 10, 25, 83, 60, 8], ⟨269, false, (221201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 11, 26, 84, 45, 80], ⟨346, true, (60379/500000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (60379/500000)⟩, ⟨269, false, (221201/500000)⟩, ⟨126, false, (230203/500000)⟩, ⟨237, true, (196649/1000000)⟩, ⟨236, true, (123347/1000000)⟩, ⟨247, true, (379577/1000000)⟩, ⟨567, true, (117491/1000000)⟩, ⟨134, false, (432501/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 74, 29, 5, 17, 75, 73], ⟨579, true, (15243/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 42, 43, 86, 87, 81, 48], ⟨368, true, (65103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [64, 32, 16, 87, 65, 11], ⟨146, false, (55281/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [65, 33, 17, 88, 65], ⟨469, false, (230127/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [66, 34, 18, 89, 65, 62], ⟨169, false, (413143/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [6, 73, 88, 47, 20, 65], ⟨278, false, (116683/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 74, 89, 48, 54, 61, 81], ⟨457, true, (1523/10000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [8, 75, 90, 49, 92, 3], ⟨467, false, (247199/1000000)⟩⟩]
def state45 : List Endpoint := [⟨467, false, (247199/1000000)⟩, ⟨457, true, (1523/10000)⟩, ⟨278, false, (116683/200000)⟩, ⟨169, false, (413143/1000000)⟩, ⟨469, false, (230127/500000)⟩, ⟨146, false, (55281/125000)⟩, ⟨368, true, (65103/500000)⟩, ⟨579, true, (15243/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 76, 91, 50, 90, 44], ⟨789, true, (45207/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [3, 78, 44, 51, 57, 2, 85], ⟨456, true, (7141/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [70, 1, 93, 26, 103, 60, 99], ⟨17, true, (124739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [63, 52, 90, 11, 105, 62, 64], ⟨26, true, (70759/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [64, 53, 91, 12, 20, 36, 1], ⟨16, true, (212621/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 85, 54, 87, 64, 106, 1], ⟨27, true, (37999/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 86, 55, 88, 38, 1], ⟨17, true, (126287/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [12, 87, 56, 89, 100, 17], ⟨267, false, (247213/1000000)⟩⟩]
def state46 : List Endpoint := [⟨267, false, (247213/1000000)⟩, ⟨17, true, (126287/1000000)⟩, ⟨27, true, (37999/250000)⟩, ⟨16, true, (212621/1000000)⟩, ⟨26, true, (70759/500000)⟩, ⟨17, true, (124739/1000000)⟩, ⟨456, true, (7141/50000)⟩, ⟨789, true, (45207/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [13, 88, 57, 90, 23, 29], ⟨347, false, (288023/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [14, 89, 58, 91, 98, 54], ⟨137, true, (90433/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,3, false⟩, [13, 86, 58, 90, 26, 56, 43], ⟨37, true, (24541/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [14, 87, 59, 91, 21, 80], ⟨127, false, (89557/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [15, 88, 60, 92, 47, 34], ⟨267, true, (13899/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [16, 89, 61, 93, 33, 51], ⟨467, true, (34703/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [17, 90, 62, 94, 80, 18], ⟨479, false, (14271/40000)⟩⟩, ⟨.polynomial 60, [11, 114, 108], ⟨24, true, (163759/500000)⟩⟩]
def state47 : List Endpoint := [⟨24, true, (163759/500000)⟩, ⟨479, false, (14271/40000)⟩, ⟨467, true, (34703/250000)⟩, ⟨267, true, (13899/100000)⟩, ⟨127, false, (89557/250000)⟩, ⟨37, true, (24541/100000)⟩, ⟨137, true, (90433/500000)⟩, ⟨347, false, (288023/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 89, [58, 9, 98], ⟨14, true, (390429/1000000)⟩⟩, ⟨.polynomial 61, [115, 10, 56], ⟨15, true, (324371/1000000)⟩⟩, ⟨.polynomial 63, [29, 109, 103], ⟨239, true, (382649/1000000)⟩⟩, ⟨.polynomial 64, [112, 111, 17], ⟨245, true, (16441/50000)⟩⟩, ⟨.polynomial 0, [113, 55, 40], ⟨124, true, (710301/1000000)⟩⟩, ⟨.polynomial 1, [114, 43, 59], ⟨249, true, (709811/1000000)⟩⟩, ⟨.polynomial 92, [63, 113, 29], ⟨259, true, (366309/1000000)⟩⟩, ⟨.polynomial 65, [10, 114, 99], ⟨269, true, (32499/100000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (32499/100000)⟩, ⟨259, true, (366309/1000000)⟩, ⟨249, true, (709811/1000000)⟩, ⟨124, true, (710301/1000000)⟩, ⟨245, true, (16441/50000)⟩, ⟨239, true, (382649/1000000)⟩, ⟨15, true, (324371/1000000)⟩, ⟨14, true, (390429/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨269, true, (32499/100000)⟩, ⟨259, true, (366309/1000000)⟩, ⟨249, true, (709811/1000000)⟩, ⟨124, true, (710301/1000000)⟩, ⟨245, true, (16441/50000)⟩, ⟨239, true, (382649/1000000)⟩, ⟨15, true, (324371/1000000)⟩, ⟨14, true, (390429/1000000)⟩, ⟨24, true, (163759/500000)⟩, ⟨479, false, (14271/40000)⟩, ⟨467, true, (34703/250000)⟩, ⟨267, true, (13899/100000)⟩, ⟨127, false, (89557/250000)⟩, ⟨37, true, (24541/100000)⟩, ⟨137, true, (90433/500000)⟩, ⟨347, false, (288023/500000)⟩, ⟨267, false, (247213/1000000)⟩, ⟨27, true, (37999/250000)⟩, ⟨16, true, (212621/1000000)⟩, ⟨26, true, (70759/500000)⟩, ⟨456, true, (7141/50000)⟩, ⟨467, false, (247199/1000000)⟩, ⟨457, true, (1523/10000)⟩, ⟨278, false, (116683/200000)⟩, ⟨169, false, (413143/1000000)⟩, ⟨469, false, (230127/500000)⟩, ⟨146, false, (55281/125000)⟩, ⟨368, true, (65103/500000)⟩, ⟨579, true, (15243/125000)⟩, ⟨346, true, (60379/500000)⟩, ⟨269, false, (221201/500000)⟩, ⟨126, false, (230203/500000)⟩, ⟨236, true, (123347/1000000)⟩, ⟨247, true, (379577/1000000)⟩, ⟨567, true, (117491/1000000)⟩, ⟨134, false, (432501/500000)⟩, ⟨13, true, (321863/1000000)⟩, ⟨149, true, (1697/10000)⟩, ⟨148, true, (372583/1000000)⟩, ⟨125, true, (483729/1000000)⟩, ⟨247, false, (69523/125000)⟩, ⟨69, true, (331447/1000000)⟩, ⟨49, true, (50527/100000)⟩, ⟨479, true, (227311/1000000)⟩, ⟨126, true, (73553/250000)⟩, ⟨127, true, (2841/12500)⟩, ⟨469, true, (29357/100000)⟩, ⟨268, true, (24619/200000)⟩, ⟨689, true, (166201/1000000)⟩, ⟨136, true, (83043/500000)⟩, ⟨248, true, (16051/125000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 50, 51, 53, 55, 58, 59, 61, 62, 67, 68, 69, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 93, [11, 47, 63], ⟨278, true, (71017/200000)⟩⟩, ⟨.polynomial 66, [30, 73, 47], ⟨349, true, (7927/15625)⟩⟩, ⟨.polynomial 94, [51, 29, 67], ⟨138, true, (97323/250000)⟩⟩, ⟨.polynomial 67, [76, 30, 66], ⟨378, true, (158103/500000)⟩⟩, ⟨.polynomial 95, [31, 76, 52], ⟨389, true, (389407/1000000)⟩⟩, ⟨.polynomial 68, [73, 15, 71], ⟨146, true, (81203/250000)⟩⟩, ⟨.polynomial 106, [14, 45, 93, 10, 63], ⟨25, true, (215643/1000000)⟩⟩, ⟨.polynomial 72, [87, 9, 12, 57, 61], ⟨234, true, (32843/250000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (32843/250000)⟩, ⟨25, true, (215643/1000000)⟩, ⟨146, true, (81203/250000)⟩, ⟨389, true, (389407/1000000)⟩, ⟨378, true, (158103/500000)⟩, ⟨138, true, (97323/250000)⟩, ⟨349, true, (7927/15625)⟩, ⟨278, true, (71017/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 73, [16, 77, 50, 12, 64], ⟨45, true, (44861/200000)⟩⟩, ⟨.polynomial 8, [1, 3, 88, 84, 66], ⟨346, true, (1529/12500)⟩⟩, ⟨.polynomial 9, [2, 48, 13, 84, 45], ⟨248, true, (132953/1000000)⟩⟩, ⟨.polynomial 96, [15, 48, 14, 80, 67], ⟨145, true, (139029/1000000)⟩⟩, ⟨.polynomial 109, [19, 78, 30, 80, 38], ⟨17, true, (63407/500000)⟩⟩, ⟨.polynomial 74, [57, 75, 13, 79, 37], ⟨267, true, (17423/125000)⟩⟩, ⟨.polynomial 97, [61, 76, 14, 77, 30], ⟨689, true, (84283/500000)⟩⟩, ⟨.polynomial 75, [9, 77, 61, 81, 39], ⟨467, true, (87/625)⟩⟩]
def state50 : List Endpoint := [⟨467, true, (87/625)⟩, ⟨689, true, (84283/500000)⟩, ⟨267, true, (17423/125000)⟩, ⟨17, true, (63407/500000)⟩, ⟨145, true, (139029/1000000)⟩, ⟨248, true, (132953/1000000)⟩, ⟨346, true, (1529/12500)⟩, ⟨45, true, (44861/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 98, [49, 80, 15, 84, 28], ⟨478, true, (95363/500000)⟩⟩, ⟨.polynomial 99, [85, 79, 60, 83, 38], ⟨179, true, (24101/200000)⟩⟩, ⟨.polynomial 19, [95, 3, 94, 80, 48], ⟨789, true, (7253/40000)⟩⟩, ⟨.polynomial 100, [99, 60, 14, 38, 24, 101, 73], ⟨36, true, (69321/500000)⟩⟩, ⟨.polynomial 79, [86, 12, 93, 23, 34, 99, 60], ⟨136, true, (170979/1000000)⟩⟩, ⟨.polynomial 80, [84, 23, 2, 100, 83, 10, 61], ⟨689, true, (85619/500000)⟩⟩, ⟨.polynomial 101, [60, 54, 19, 101, 96, 66, 57], ⟨268, true, (25323/200000)⟩⟩, ⟨.polynomial 81, [14, 37, 45, 59, 107, 98, 76], ⟨47, true, (175849/1000000)⟩⟩]
def state51 : List Endpoint := [⟨47, true, (175849/1000000)⟩, ⟨268, true, (25323/200000)⟩, ⟨689, true, (85619/500000)⟩, ⟨136, true, (170979/1000000)⟩, ⟨36, true, (69321/500000)⟩, ⟨789, true, (7253/40000)⟩, ⟨179, true, (24101/200000)⟩, ⟨478, true, (95363/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 107, [17, 67, 108, 26, 41, 93, 84], ⟨257, true, (156461/1000000)⟩⟩, ⟨.polynomial 82, [111, 68, 109, 23, 38, 94, 85], ⟨357, true, (232393/1000000)⟩⟩, ⟨.polynomial 102, [30, 8, 95, 71, 27, 94, 82], ⟨157, true, (10819/100000)⟩⟩, ⟨.polynomial 33, [106, 9, 27, 95, 29, 93, 39], ⟨469, true, (29993/100000)⟩⟩, ⟨.polynomial 33, [107, 10, 28, 96, 30, 94, 53], ⟨127, true, (233443/1000000)⟩⟩, ⟨.polynomial 36, [115, 95, 35, 102, 65, 63, 82], ⟨67, true, (134437/1000000)⟩⟩, ⟨.polynomial 103, [38, 12, 37, 107, 117, 73, 87], ⟨79, true, (110573/1000000)⟩⟩, ⟨.polynomial 37, [34, 93, 25, 108, 110, 13, 40], ⟨126, true, (301233/1000000)⟩⟩]
def state52 : List Endpoint := [⟨126, true, (301233/1000000)⟩, ⟨79, true, (110573/1000000)⟩, ⟨67, true, (134437/1000000)⟩, ⟨127, true, (233443/1000000)⟩, ⟨469, true, (29993/100000)⟩, ⟨157, true, (10819/100000)⟩, ⟨357, true, (232393/1000000)⟩, ⟨257, true, (156461/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨126, true, (301233/1000000)⟩, ⟨79, true, (110573/1000000)⟩, ⟨67, true, (134437/1000000)⟩, ⟨127, true, (233443/1000000)⟩, ⟨469, true, (29993/100000)⟩, ⟨157, true, (10819/100000)⟩, ⟨357, true, (232393/1000000)⟩, ⟨257, true, (156461/1000000)⟩, ⟨47, true, (175849/1000000)⟩, ⟨268, true, (25323/200000)⟩, ⟨689, true, (85619/500000)⟩, ⟨136, true, (170979/1000000)⟩, ⟨36, true, (69321/500000)⟩, ⟨789, true, (7253/40000)⟩, ⟨179, true, (24101/200000)⟩, ⟨478, true, (95363/500000)⟩, ⟨467, true, (87/625)⟩, ⟨267, true, (17423/125000)⟩, ⟨17, true, (63407/500000)⟩, ⟨145, true, (139029/1000000)⟩, ⟨248, true, (132953/1000000)⟩, ⟨346, true, (1529/12500)⟩, ⟨234, true, (32843/250000)⟩, ⟨146, true, (81203/250000)⟩, ⟨378, true, (158103/500000)⟩, ⟨124, true, (710301/1000000)⟩, ⟨245, true, (16441/50000)⟩, ⟨239, true, (382649/1000000)⟩, ⟨24, true, (163759/500000)⟩, ⟨37, true, (24541/100000)⟩, ⟨347, false, (288023/500000)⟩, ⟨27, true, (37999/250000)⟩, ⟨456, true, (7141/50000)⟩, ⟨457, true, (1523/10000)⟩, ⟨278, false, (116683/200000)⟩, ⟨146, false, (55281/125000)⟩, ⟨579, true, (15243/125000)⟩, ⟨269, false, (221201/500000)⟩, ⟨126, false, (230203/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24, 26, 28, 35, 36, 37, 40, 45, 47, 49, 52, 54, 55, 58, 60, 62, 63, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 37, [25, 50, 23, 65, 67, 14, 38], ⟨479, true, (233429/1000000)⟩⟩, ⟨.polynomial 108, [30, 2, 60], ⟨39, true, (448983/1000000)⟩⟩, ⟨.polynomial 39, [10, 20, 58], ⟨14, true, (395663/1000000)⟩⟩, ⟨.polynomial 40, [11, 4, 2], ⟨49, true, (519851/1000000)⟩⟩, ⟨.polynomial 104, [76, 22, 9], ⟨15, true, (82001/250000)⟩⟩, ⟨.polynomial 42, [7, 75, 56], ⟨78, true, (320437/1000000)⟩⟩, ⟨.polynomial 43, [8, 7, 56], ⟨69, true, (33801/100000)⟩⟩, ⟨.polynomial 46, [74, 7, 30], ⟨124, true, (143809/200000)⟩⟩]
def state53 : List Endpoint := [⟨124, true, (143809/200000)⟩, ⟨69, true, (33801/100000)⟩, ⟨78, true, (320437/1000000)⟩, ⟨15, true, (82001/250000)⟩, ⟨49, true, (519851/1000000)⟩, ⟨14, true, (395663/1000000)⟩, ⟨39, true, (448983/1000000)⟩, ⟨479, true, (233429/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [53, 11, 64], ⟨247, false, (137513/250000)⟩⟩, ⟨.polynomial 105, [16, 12, 14], ⟨125, true, (249047/500000)⟩⟩, ⟨.polynomial 49, [17, 75, 46], ⟨259, true, (74281/200000)⟩⟩, ⟨.polynomial 50, [28, 45, 62], ⟨268, false, (351031/1000000)⟩⟩, ⟨.polynomial 51, [29, 77, 62], ⟨269, true, (40673/125000)⟩⟩, ⟨.polynomial 52, [43, 74, 29], ⟨346, false, (171923/500000)⟩⟩, ⟨.polynomial 53, [70, 30, 68], ⟨146, true, (813/2500)⟩⟩, ⟨.polynomial 54, [71, 30, 67], ⟨148, true, (188363/500000)⟩⟩]
def state54 : List Endpoint := [⟨148, true, (188363/500000)⟩, ⟨146, true, (813/2500)⟩, ⟨346, false, (171923/500000)⟩, ⟨269, true, (40673/125000)⟩, ⟨268, false, (351031/1000000)⟩, ⟨259, true, (74281/200000)⟩, ⟨125, true, (249047/500000)⟩, ⟨247, false, (137513/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 88, [70, 30, 66], ⟨169, true, (61301/200000)⟩⟩, ⟨.polynomial 56, [0, 54], ⟨129, true, (34791/200000)⟩⟩, ⟨.polynomial 57, [1, 53], ⟨149, true, (174001/1000000)⟩⟩, ⟨.polynomial 58, [14], ⟨13, true, (82001/250000)⟩⟩, ⟨.polynomial 59, [39], ⟨134, false, (860971/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [70, 42, 94, 33, 93, 27, 54], ⟨567, true, (59357/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 27, 40, 94, 50, 48, 14], ⟨247, true, (191469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 33, 16, 93, 99, 91, 50], ⟨236, true, (123733/1000000)⟩⟩]
def state55 : List Endpoint := [⟨236, true, (123733/1000000)⟩, ⟨247, true, (191469/500000)⟩, ⟨567, true, (59357/500000)⟩, ⟨134, false, (860971/1000000)⟩, ⟨13, true, (82001/250000)⟩, ⟨149, true, (174001/1000000)⟩, ⟨129, true, (34791/200000)⟩, ⟨169, true, (61301/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 37, 25, 18, 100, 92, 51], ⟨237, true, (49723/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [70, 10, 25, 92, 70], ⟨126, false, (91659/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [71, 11, 26, 93, 70, 8], ⟨269, false, (439837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [72, 12, 27, 94, 49, 90], ⟨346, true, (61189/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [73, 84, 31, 5, 17, 85, 83], ⟨579, true, (6127/50000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 45, 46, 96, 97, 91, 53], ⟨368, true, (65369/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [74, 34, 17, 97, 75, 11], ⟨146, false, (13739/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [75, 35, 18, 98, 75], ⟨469, false, (458111/1000000)⟩⟩]
def state56 : List Endpoint := [⟨469, false, (458111/1000000)⟩, ⟨146, false, (13739/31250)⟩, ⟨368, true, (65369/500000)⟩, ⟨579, true, (6127/50000)⟩, ⟨346, true, (61189/500000)⟩, ⟨269, false, (439837/1000000)⟩, ⟨126, false, (91659/200000)⟩, ⟨237, true, (49723/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [76, 36, 19, 99, 75, 72], ⟨169, false, (25821/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [6, 83, 98, 50, 21, 75], ⟨278, false, (290031/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 84, 99, 51, 60, 66, 91], ⟨457, true, (38349/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [8, 85, 100, 52, 102, 3], ⟨467, false, (3059/12500)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 87, 45, 53, 62, 1, 94], ⟨456, true, (143991/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [67, 53, 98, 9, 113, 65, 68], ⟨26, true, (28679/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [68, 54, 99, 10, 18, 35, 56], ⟨16, true, (43767/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 93, 55, 95, 67, 114, 1], ⟨27, true, (38317/250000)⟩⟩]
def state57 : List Endpoint := [⟨27, true, (38317/250000)⟩, ⟨16, true, (43767/200000)⟩, ⟨26, true, (28679/200000)⟩, ⟨456, true, (143991/1000000)⟩, ⟨467, false, (3059/12500)⟩, ⟨457, true, (38349/250000)⟩, ⟨278, false, (290031/500000)⟩, ⟨169, false, (25821/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨27, true, (38317/250000)⟩, ⟨16, true, (43767/200000)⟩, ⟨26, true, (28679/200000)⟩, ⟨456, true, (143991/1000000)⟩, ⟨467, false, (3059/12500)⟩, ⟨457, true, (38349/250000)⟩, ⟨278, false, (290031/500000)⟩, ⟨169, false, (25821/62500)⟩, ⟨469, false, (458111/1000000)⟩, ⟨146, false, (13739/31250)⟩, ⟨368, true, (65369/500000)⟩, ⟨579, true, (6127/50000)⟩, ⟨346, true, (61189/500000)⟩, ⟨269, false, (439837/1000000)⟩, ⟨126, false, (91659/200000)⟩, ⟨237, true, (49723/250000)⟩, ⟨236, true, (123733/1000000)⟩, ⟨247, true, (191469/500000)⟩, ⟨567, true, (59357/500000)⟩, ⟨134, false, (860971/1000000)⟩, ⟨13, true, (82001/250000)⟩, ⟨149, true, (174001/1000000)⟩, ⟨148, true, (188363/500000)⟩, ⟨146, true, (813/2500)⟩, ⟨346, false, (171923/500000)⟩, ⟨269, true, (40673/125000)⟩, ⟨125, true, (249047/500000)⟩, ⟨247, false, (137513/250000)⟩, ⟨69, true, (33801/100000)⟩, ⟨49, true, (519851/1000000)⟩, ⟨14, true, (395663/1000000)⟩, ⟨39, true, (448983/1000000)⟩, ⟨479, true, (233429/1000000)⟩, ⟨126, true, (301233/1000000)⟩, ⟨127, true, (233443/1000000)⟩, ⟨469, true, (29993/100000)⟩, ⟨157, true, (10819/100000)⟩, ⟨257, true, (156461/1000000)⟩, ⟨47, true, (175849/1000000)⟩, ⟨268, true, (25323/200000)⟩, ⟨689, true, (85619/500000)⟩, ⟨136, true, (170979/1000000)⟩, ⟨36, true, (69321/500000)⟩, ⟨179, true, (24101/200000)⟩, ⟨467, true, (87/625)⟩, ⟨248, true, (132953/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 31, 33, 36, 37, 38, 39, 40, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 56, 60, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [9, 61, 44, 63, 30, 1], ⟨17, true, (64993/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [10, 62, 45, 64, 75, 15], ⟨267, false, (122367/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [11, 63, 46, 65, 21, 26], ⟨347, false, (569459/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 64, 47, 66, 73, 44], ⟨137, true, (182971/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,3, false⟩, [11, 61, 47, 65, 24, 46, 35], ⟨37, true, (31391/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [12, 62, 48, 66, 19, 55], ⟨127, false, (357577/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [13, 63, 49, 67, 39, 31], ⟨267, true, (2204/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [14, 64, 50, 68, 30, 42], ⟨467, true, (140721/1000000)⟩⟩]
def state58 : List Endpoint := [⟨467, true, (140721/1000000)⟩, ⟨267, true, (2204/15625)⟩, ⟨127, false, (357577/1000000)⟩, ⟨37, true, (31391/125000)⟩, ⟨137, true, (182971/1000000)⟩, ⟨347, false, (569459/1000000)⟩, ⟨267, false, (122367/500000)⟩, ⟨17, true, (64993/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [15, 65, 51, 69, 55, 16], ⟨479, false, (71229/200000)⟩⟩, ⟨.polynomial 60, [11, 89, 83], ⟨24, true, (65879/200000)⟩⟩, ⟨.polynomial 89, [48, 9, 73], ⟨14, true, (79767/200000)⟩⟩, ⟨.polynomial 61, [90, 10, 47], ⟨15, true, (41397/125000)⟩⟩, ⟨.polynomial 63, [27, 84, 78], ⟨239, true, (96223/250000)⟩⟩, ⟨.polynomial 64, [87, 86, 16], ⟨245, true, (329991/1000000)⟩⟩, ⟨.polynomial 0, [88, 47, 37], ⟨124, true, (719433/1000000)⟩⟩, ⟨.polynomial 1, [89, 40, 50], ⟨249, true, (359157/500000)⟩⟩]
def state59 : List Endpoint := [⟨249, true, (359157/500000)⟩, ⟨124, true, (719433/1000000)⟩, ⟨245, true, (329991/1000000)⟩, ⟨239, true, (96223/250000)⟩, ⟨15, true, (41397/125000)⟩, ⟨14, true, (79767/200000)⟩, ⟨24, true, (65879/200000)⟩, ⟨479, false, (71229/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 92, [53, 88, 27], ⟨259, true, (372001/1000000)⟩⟩, ⟨.polynomial 65, [10, 89, 74], ⟨269, true, (20441/62500)⟩⟩, ⟨.polynomial 93, [11, 57, 76], ⟨278, true, (360671/1000000)⟩⟩, ⟨.polynomial 66, [31, 86, 54], ⟨349, true, (128827/250000)⟩⟩, ⟨.polynomial 94, [61, 30, 80], ⟨138, true, (394717/1000000)⟩⟩, ⟨.polynomial 67, [89, 31, 79], ⟨378, true, (158369/500000)⟩⟩, ⟨.polynomial 95, [32, 89, 62], ⟨389, true, (12343/31250)⟩⟩, ⟨.polynomial 68, [86, 15, 84], ⟨146, true, (326721/1000000)⟩⟩]
def state60 : List Endpoint := [⟨146, true, (326721/1000000)⟩, ⟨389, true, (12343/31250)⟩, ⟨378, true, (158369/500000)⟩, ⟨138, true, (394717/1000000)⟩, ⟨349, true, (128827/250000)⟩, ⟨278, true, (360671/1000000)⟩, ⟨269, true, (20441/62500)⟩, ⟨259, true, (372001/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 106, [14, 50, 106, 10, 76], ⟨25, true, (111101/500000)⟩⟩, ⟨.polynomial 72, [100, 9, 12, 70, 74], ⟨234, true, (134599/1000000)⟩⟩, ⟨.polynomial 73, [16, 90, 55, 12, 77], ⟨45, true, (57667/250000)⟩⟩, ⟨.polynomial 8, [1, 3, 101, 97, 79], ⟨346, true, (123809/1000000)⟩⟩, ⟨.polynomial 9, [2, 50, 13, 97, 47], ⟨248, true, (68303/500000)⟩⟩, ⟨.polynomial 96, [15, 50, 14, 93, 80], ⟨145, true, (35461/250000)⟩⟩, ⟨.polynomial 109, [19, 91, 31, 93, 39], ⟨17, true, (130657/1000000)⟩⟩, ⟨.polynomial 74, [64, 88, 13, 92, 38], ⟨267, true, (17679/125000)⟩⟩]
def state61 : List Endpoint := [⟨267, true, (17679/125000)⟩, ⟨17, true, (130657/1000000)⟩, ⟨145, true, (35461/250000)⟩, ⟨248, true, (68303/500000)⟩, ⟨346, true, (123809/1000000)⟩, ⟨45, true, (57667/250000)⟩, ⟨234, true, (134599/1000000)⟩, ⟨25, true, (111101/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 97, [71, 89, 14, 90, 30], ⟨689, true, (43099/250000)⟩⟩, ⟨.polynomial 75, [9, 90, 68, 94, 40], ⟨467, true, (141063/1000000)⟩⟩, ⟨.polynomial 98, [51, 93, 15, 97, 28], ⟨478, true, (967/5000)⟩⟩, ⟨.polynomial 99, [98, 92, 67, 96, 39], ⟨179, true, (124051/1000000)⟩⟩, ⟨.polynomial 19, [108, 3, 107, 93, 49], ⟨789, true, (22899/125000)⟩⟩, ⟨.polynomial 100, [112, 65, 14, 39, 24, 114, 86], ⟨36, true, (141321/1000000)⟩⟩, ⟨.polynomial 79, [99, 12, 106, 23, 34, 112, 65], ⟨136, true, (175331/1000000)⟩⟩, ⟨.polynomial 80, [97, 23, 2, 113, 96, 10, 66], ⟨689, true, (87759/500000)⟩⟩]
def state62 : List Endpoint := [⟨689, true, (87759/500000)⟩, ⟨136, true, (175331/1000000)⟩, ⟨36, true, (141321/1000000)⟩, ⟨789, true, (22899/125000)⟩, ⟨179, true, (124051/1000000)⟩, ⟨478, true, (967/5000)⟩, ⟨467, true, (141063/1000000)⟩, ⟨689, true, (43099/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨689, true, (87759/500000)⟩, ⟨136, true, (175331/1000000)⟩, ⟨36, true, (141321/1000000)⟩, ⟨789, true, (22899/125000)⟩, ⟨179, true, (124051/1000000)⟩, ⟨478, true, (967/5000)⟩, ⟨467, true, (141063/1000000)⟩, ⟨267, true, (17679/125000)⟩, ⟨17, true, (130657/1000000)⟩, ⟨145, true, (35461/250000)⟩, ⟨248, true, (68303/500000)⟩, ⟨346, true, (123809/1000000)⟩, ⟨45, true, (57667/250000)⟩, ⟨234, true, (134599/1000000)⟩, ⟨25, true, (111101/500000)⟩, ⟨146, true, (326721/1000000)⟩, ⟨378, true, (158369/500000)⟩, ⟨138, true, (394717/1000000)⟩, ⟨349, true, (128827/250000)⟩, ⟨269, true, (20441/62500)⟩, ⟨259, true, (372001/1000000)⟩, ⟨249, true, (359157/500000)⟩, ⟨124, true, (719433/1000000)⟩, ⟨245, true, (329991/1000000)⟩, ⟨239, true, (96223/250000)⟩, ⟨15, true, (41397/125000)⟩, ⟨14, true, (79767/200000)⟩, ⟨24, true, (65879/200000)⟩, ⟨479, false, (71229/200000)⟩, ⟨127, false, (357577/1000000)⟩, ⟨37, true, (31391/125000)⟩, ⟨137, true, (182971/1000000)⟩, ⟨347, false, (569459/1000000)⟩, ⟨27, true, (38317/250000)⟩, ⟨456, true, (143991/1000000)⟩, ⟨457, true, (38349/250000)⟩, ⟨278, false, (290031/500000)⟩, ⟨469, false, (458111/1000000)⟩, ⟨146, false, (13739/31250)⟩, ⟨579, true, (6127/50000)⟩, ⟨269, false, (439837/1000000)⟩, ⟨126, false, (91659/200000)⟩, ⟨236, true, (123733/1000000)⟩, ⟨567, true, (59357/500000)⟩, ⟨134, false, (860971/1000000)⟩, ⟨13, true, (82001/250000)⟩, ⟨148, true, (188363/500000)⟩, ⟨479, true, (233429/1000000)⟩, ⟨126, true, (301233/1000000)⟩, ⟨127, true, (233443/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨34, false, (10380733517/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 40, 43, 45, 46, 48, 49, 51, 53, 54, 56, 58, 59, 60, 62, 72, 73, 74, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 101, [46, 42, 17, 78, 73, 48, 44], ⟨268, true, (25863/200000)⟩⟩, ⟨.polynomial 81, [13, 32, 36, 46, 84, 75, 53], ⟨47, true, (179193/1000000)⟩⟩, ⟨.polynomial 107, [16, 49, 85, 23, 35, 70, 61], ⟨257, true, (32203/200000)⟩⟩, ⟨.polynomial 82, [88, 50, 86, 21, 33, 71, 62], ⟨357, true, (237909/1000000)⟩⟩, ⟨.polynomial 102, [27, 8, 72, 53, 24, 71, 59], ⟨157, true, (3467/31250)⟩⟩, ⟨.polynomial 33, [83, 9, 24, 72, 26, 70, 34], ⟨469, true, (304147/1000000)⟩⟩, ⟨.polynomial 33, [84, 10, 25, 73, 27, 71, 43], ⟨127, true, (237401/1000000)⟩⟩, ⟨.polynomial 36, [92, 72, 32, 79, 52, 50, 59], ⟨67, true, (3411/25000)⟩⟩]
def state63 : List Endpoint := [⟨67, true, (3411/25000)⟩, ⟨127, true, (237401/1000000)⟩, ⟨469, true, (304147/1000000)⟩, ⟨157, true, (3467/31250)⟩, ⟨357, true, (237909/1000000)⟩, ⟨257, true, (32203/200000)⟩, ⟨47, true, (179193/1000000)⟩, ⟨268, true, (25863/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 103, [35, 12, 34, 84, 94, 55, 64], ⟨79, true, (22741/200000)⟩⟩, ⟨.polynomial 37, [31, 70, 24, 85, 87, 13, 37], ⟨126, true, (12223/40000)⟩⟩, ⟨.polynomial 37, [32, 71, 25, 86, 88, 14, 51], ⟨479, true, (47493/200000)⟩⟩, ⟨.polynomial 39, [9, 19, 78], ⟨14, true, (8057/20000)⟩⟩, ⟨.polynomial 40, [10, 3, 1], ⟨49, true, (530363/1000000)⟩⟩, ⟨.polynomial 104, [96, 21, 8], ⟨15, true, (334601/1000000)⟩⟩, ⟨.polynomial 42, [6, 95, 76], ⟨78, true, (8061/25000)⟩⟩, ⟨.polynomial 43, [7, 6, 76], ⟨69, true, (68629/200000)⟩⟩]
def state64 : List Endpoint := [⟨69, true, (68629/200000)⟩, ⟨78, true, (8061/25000)⟩, ⟨15, true, (334601/1000000)⟩, ⟨49, true, (530363/1000000)⟩, ⟨14, true, (8057/20000)⟩, ⟨479, true, (47493/200000)⟩, ⟨126, true, (12223/40000)⟩, ⟨79, true, (22741/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [94, 6, 31], ⟨124, true, (45331/62500)⟩⟩, ⟨.polynomial 87, [72, 93, 6], ⟨247, false, (54603/100000)⟩⟩, ⟨.polynomial 105, [15, 11, 13], ⟨125, true, (6367/12500)⟩⟩, ⟨.polynomial 49, [16, 95, 58], ⟨259, true, (75311/200000)⟩⟩, ⟨.polynomial 50, [27, 56, 82], ⟨268, false, (34563/100000)⟩⟩, ⟨.polynomial 51, [28, 97, 82], ⟨269, true, (40929/125000)⟩⟩, ⟨.polynomial 52, [54, 94, 28], ⟨346, false, (83849/250000)⟩⟩, ⟨.polynomial 53, [90, 29, 88], ⟨146, true, (327063/1000000)⟩⟩]
def state65 : List Endpoint := [⟨146, true, (327063/1000000)⟩, ⟨346, false, (83849/250000)⟩, ⟨269, true, (40929/125000)⟩, ⟨268, false, (34563/100000)⟩, ⟨259, true, (75311/200000)⟩, ⟨125, true, (6367/12500)⟩, ⟨247, false, (54603/100000)⟩, ⟨124, true, (45331/62500)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 54, [91, 29, 87], ⟨148, true, (1897/5000)⟩⟩, ⟨.polynomial 88, [90, 29, 86], ⟨169, true, (310051/1000000)⟩⟩, ⟨.polynomial 56, [0, 66], ⟨129, true, (35349/200000)⟩⟩, ⟨.polynomial 57, [1, 65], ⟨149, true, (88401/500000)⟩⟩, ⟨.polynomial 58, [14], ⟨13, true, (334601/1000000)⟩⟩, ⟨.polynomial 59, [38], ⟨134, false, (214539/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [90, 41, 114, 32, 113, 26, 65], ⟨567, true, (59859/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [89, 26, 39, 114, 58, 54, 14], ⟨247, true, (385299/1000000)⟩⟩]
def state66 : List Endpoint := [⟨247, true, (385299/1000000)⟩, ⟨567, true, (59859/500000)⟩, ⟨134, false, (214539/250000)⟩, ⟨13, true, (334601/1000000)⟩, ⟨149, true, (88401/500000)⟩, ⟨129, true, (35349/200000)⟩, ⟨169, true, (310051/1000000)⟩, ⟨148, true, (1897/5000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨247, true, (385299/1000000)⟩, ⟨567, true, (59859/500000)⟩, ⟨134, false, (214539/250000)⟩, ⟨13, true, (334601/1000000)⟩, ⟨149, true, (88401/500000)⟩, ⟨129, true, (35349/200000)⟩, ⟨169, true, (310051/1000000)⟩, ⟨148, true, (1897/5000)⟩, ⟨146, true, (327063/1000000)⟩, ⟨346, false, (83849/250000)⟩, ⟨269, true, (40929/125000)⟩, ⟨268, false, (34563/100000)⟩, ⟨259, true, (75311/200000)⟩, ⟨125, true, (6367/12500)⟩, ⟨247, false, (54603/100000)⟩, ⟨69, true, (68629/200000)⟩, ⟨78, true, (8061/25000)⟩, ⟨49, true, (530363/1000000)⟩, ⟨14, true, (8057/20000)⟩, ⟨479, true, (47493/200000)⟩, ⟨126, true, (12223/40000)⟩, ⟨79, true, (22741/200000)⟩, ⟨127, true, (237401/1000000)⟩, ⟨469, true, (304147/1000000)⟩, ⟨157, true, (3467/31250)⟩, ⟨257, true, (32203/200000)⟩, ⟨47, true, (179193/1000000)⟩, ⟨268, true, (25863/200000)⟩, ⟨689, true, (87759/500000)⟩, ⟨136, true, (175331/1000000)⟩, ⟨789, true, (22899/125000)⟩, ⟨179, true, (124051/1000000)⟩, ⟨467, true, (141063/1000000)⟩, ⟨267, true, (17679/125000)⟩, ⟨17, true, (130657/1000000)⟩, ⟨248, true, (68303/500000)⟩, ⟨234, true, (134599/1000000)⟩, ⟨378, true, (158369/500000)⟩, ⟨245, true, (329991/1000000)⟩, ⟨239, true, (96223/250000)⟩, ⟨24, true, (65879/200000)⟩, ⟨347, false, (569459/1000000)⟩, ⟨27, true, (38317/250000)⟩, ⟨456, true, (143991/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 42, 45, 48, 55, 56, 59, 64, 65, 66, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [51, 28, 15, 74, 80, 72, 39], ⟨236, true, (123971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [52, 31, 22, 17, 81, 73, 40], ⟨237, true, (200379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [52, 10, 22, 73, 52], ⟨126, false, (28527/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [53, 11, 23, 74, 52, 8], ⟨269, false, (218839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [54, 12, 24, 75, 40, 71], ⟨346, true, (61931/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 65, 27, 5, 17, 66, 64], ⟨579, true, (61543/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [20, 38, 39, 77, 78, 72, 43], ⟨368, true, (131107/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [56, 30, 17, 78, 57, 11], ⟨146, false, (437303/1000000)⟩⟩]
def state67 : List Endpoint := [⟨146, false, (437303/1000000)⟩, ⟨368, true, (131107/1000000)⟩, ⟨579, true, (61543/500000)⟩, ⟨346, true, (61931/500000)⟩, ⟨269, false, (218839/500000)⟩, ⟨126, false, (28527/62500)⟩, ⟨237, true, (200379/1000000)⟩, ⟨236, true, (123971/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [57, 31, 18, 79, 57], ⟨469, false, (456063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [58, 32, 19, 80, 57, 54], ⟨169, false, (413129/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [6, 64, 79, 43, 21, 57], ⟨278, false, (144363/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 65, 80, 44, 49, 54, 72], ⟨457, true, (154191/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [8, 66, 81, 45, 83, 3], ⟨467, false, (242489/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [2, 68, 40, 46, 51, 1, 75], ⟨456, true, (144871/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [55, 46, 79, 9, 94, 54, 56], ⟨26, true, (28943/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [56, 47, 80, 10, 18, 33, 49], ⟨16, true, (225629/1000000)⟩⟩]
def state68 : List Endpoint := [⟨16, true, (225629/1000000)⟩, ⟨26, true, (28943/200000)⟩, ⟨456, true, (144871/1000000)⟩, ⟨467, false, (242489/1000000)⟩, ⟨457, true, (154191/1000000)⟩, ⟨278, false, (144363/250000)⟩, ⟨169, false, (413129/1000000)⟩, ⟨469, false, (456063/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [8, 74, 48, 76, 56, 95, 1], ⟨27, true, (154271/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [9, 75, 49, 77, 35, 1], ⟨17, true, (16707/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [10, 76, 50, 78, 89, 15], ⟨267, false, (121259/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [11, 77, 51, 79, 21, 28], ⟨347, false, (564481/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 78, 52, 80, 87, 49], ⟨137, true, (92439/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [11, 75, 52, 79, 18, 69], ⟨127, false, (89243/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [12, 76, 53, 80, 42, 32], ⟨267, true, (142497/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [13, 77, 54, 81, 31, 46], ⟨467, true, (35523/250000)⟩⟩]
def state69 : List Endpoint := [⟨467, true, (35523/250000)⟩, ⟨267, true, (142497/1000000)⟩, ⟨127, false, (89243/250000)⟩, ⟨137, true, (92439/500000)⟩, ⟨347, false, (564481/1000000)⟩, ⟨267, false, (121259/500000)⟩, ⟨17, true, (16707/125000)⟩, ⟨27, true, (154271/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [14, 78, 55, 82, 69, 15], ⟨479, false, (88877/250000)⟩⟩, ⟨.polynomial 60, [10, 102, 96], ⟨24, true, (66143/200000)⟩⟩, ⟨.polynomial 89, [52, 8, 86], ⟨14, true, (405849/1000000)⟩⟩, ⟨.polynomial 61, [103, 9, 51], ⟨15, true, (211/625)⟩⟩, ⟨.polynomial 63, [26, 97, 91], ⟨239, true, (386379/1000000)⟩⟩, ⟨.polynomial 64, [100, 99, 15], ⟨245, true, (330871/1000000)⟩⟩, ⟨.polynomial 0, [101, 50, 38], ⟨124, true, (362819/500000)⟩⟩, ⟨.polynomial 1, [102, 41, 54], ⟨249, true, (724579/1000000)⟩⟩]
def state70 : List Endpoint := [⟨249, true, (724579/1000000)⟩, ⟨124, true, (362819/500000)⟩, ⟨245, true, (330871/1000000)⟩, ⟨239, true, (386379/1000000)⟩, ⟨15, true, (211/625)⟩, ⟨14, true, (405849/1000000)⟩, ⟨24, true, (66143/200000)⟩, ⟨479, false, (88877/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 92, [57, 101, 26], ⟨259, true, (377101/1000000)⟩⟩, ⟨.polynomial 65, [10, 102, 87], ⟨269, true, (328497/1000000)⟩⟩, ⟨.polynomial 93, [11, 61, 89], ⟨278, true, (91203/250000)⟩⟩, ⟨.polynomial 94, [64, 28, 92], ⟨138, true, (199719/500000)⟩⟩, ⟨.polynomial 67, [101, 29, 91], ⟨378, true, (317107/1000000)⟩⟩, ⟨.polynomial 95, [30, 101, 65], ⟨389, true, (3197/8000)⟩⟩, ⟨.polynomial 68, [98, 14, 96], ⟨146, true, (82023/250000)⟩⟩, ⟨.polynomial 106, [13, 52, 118, 9, 89], ⟨25, true, (7103/31250)⟩⟩]
def state71 : List Endpoint := [⟨25, true, (7103/31250)⟩, ⟨146, true, (82023/250000)⟩, ⟨389, true, (3197/8000)⟩, ⟨378, true, (317107/1000000)⟩, ⟨138, true, (199719/500000)⟩, ⟨278, true, (91203/250000)⟩, ⟨269, true, (328497/1000000)⟩, ⟨259, true, (377101/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨25, true, (7103/31250)⟩, ⟨146, true, (82023/250000)⟩, ⟨389, true, (3197/8000)⟩, ⟨378, true, (317107/1000000)⟩, ⟨138, true, (199719/500000)⟩, ⟨278, true, (91203/250000)⟩, ⟨269, true, (328497/1000000)⟩, ⟨259, true, (377101/1000000)⟩, ⟨249, true, (724579/1000000)⟩, ⟨124, true, (362819/500000)⟩, ⟨245, true, (330871/1000000)⟩, ⟨239, true, (386379/1000000)⟩, ⟨15, true, (211/625)⟩, ⟨14, true, (405849/1000000)⟩, ⟨24, true, (66143/200000)⟩, ⟨479, false, (88877/250000)⟩, ⟨127, false, (89243/250000)⟩, ⟨137, true, (92439/500000)⟩, ⟨347, false, (564481/1000000)⟩, ⟨267, false, (121259/500000)⟩, ⟨27, true, (154271/1000000)⟩, ⟨16, true, (225629/1000000)⟩, ⟨26, true, (28943/200000)⟩, ⟨456, true, (144871/1000000)⟩, ⟨467, false, (242489/1000000)⟩, ⟨457, true, (154191/1000000)⟩, ⟨278, false, (144363/250000)⟩, ⟨169, false, (413129/1000000)⟩, ⟨469, false, (456063/1000000)⟩, ⟨146, false, (437303/1000000)⟩, ⟨579, true, (61543/500000)⟩, ⟨269, false, (218839/500000)⟩, ⟨126, false, (28527/62500)⟩, ⟨236, true, (123971/1000000)⟩, ⟨247, true, (385299/1000000)⟩, ⟨567, true, (59859/500000)⟩, ⟨134, false, (214539/250000)⟩, ⟨13, true, (334601/1000000)⟩, ⟨149, true, (88401/500000)⟩, ⟨169, true, (310051/1000000)⟩, ⟨148, true, (1897/5000)⟩, ⟨247, false, (54603/100000)⟩, ⟨69, true, (68629/200000)⟩, ⟨49, true, (530363/1000000)⟩, ⟨479, true, (47493/200000)⟩, ⟨126, true, (12223/40000)⟩, ⟨127, true, (237401/1000000)⟩, ⟨469, true, (304147/1000000)⟩, ⟨268, true, (25863/200000)⟩, ⟨248, true, (68303/500000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (107207/200000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 54, 55, 57, 59, 60, 62, 63, 67, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [78, 8, 11, 49, 53], ⟨234, true, (1371/10000)⟩⟩, ⟨.polynomial 73, [15, 68, 44, 11, 56], ⟨45, true, (235299/1000000)⟩⟩, ⟨.polynomial 9, [1, 42, 11, 74, 38], ⟨248, true, (34813/250000)⟩⟩, ⟨.polynomial 96, [13, 41, 12, 70, 58], ⟨145, true, (28747/200000)⟩⟩, ⟨.polynomial 109, [17, 68, 25, 70, 33], ⟨17, true, (67147/500000)⟩⟩, ⟨.polynomial 74, [50, 65, 11, 69, 32], ⟨267, true, (8921/62500)⟩⟩, ⟨.polynomial 97, [54, 66, 12, 67, 25], ⟨689, true, (4389/25000)⟩⟩, ⟨.polynomial 75, [8, 67, 54, 71, 34], ⟨467, true, (35581/250000)⟩⟩]
def state72 : List Endpoint := [⟨467, true, (35581/250000)⟩, ⟨689, true, (4389/25000)⟩, ⟨267, true, (8921/62500)⟩, ⟨17, true, (67147/500000)⟩, ⟨145, true, (28747/200000)⟩, ⟨248, true, (34813/250000)⟩, ⟨45, true, (235299/1000000)⟩, ⟨234, true, (1371/10000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 98, [42, 70, 13, 74, 24], ⟨478, true, (97711/500000)⟩⟩, ⟨.polynomial 99, [75, 69, 53, 73, 33], ⟨179, true, (6337/50000)⟩⟩, ⟨.polynomial 19, [85, 3, 84, 70, 41], ⟨789, true, (2887/15625)⟩⟩, ⟨.polynomial 100, [89, 53, 13, 33, 22, 91, 64], ⟨36, true, (71693/500000)⟩⟩, ⟨.polynomial 79, [76, 11, 83, 21, 29, 89, 53], ⟨136, true, (17843/100000)⟩⟩, ⟨.polynomial 80, [74, 21, 2, 90, 73, 10, 54], ⟨689, true, (178597/1000000)⟩⟩, ⟨.polynomial 101, [54, 47, 18, 91, 86, 59, 50], ⟨268, true, (32803/250000)⟩⟩, ⟨.polynomial 81, [13, 32, 40, 52, 97, 88, 67], ⟨47, true, (18213/100000)⟩⟩]
def state73 : List Endpoint := [⟨47, true, (18213/100000)⟩, ⟨268, true, (32803/250000)⟩, ⟨689, true, (178597/1000000)⟩, ⟨136, true, (17843/100000)⟩, ⟨36, true, (71693/500000)⟩, ⟨789, true, (2887/15625)⟩, ⟨179, true, (6337/50000)⟩, ⟨478, true, (97711/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 107, [16, 60, 98, 24, 36, 83, 75], ⟨257, true, (32877/200000)⟩⟩, ⟨.polynomial 102, [27, 7, 84, 63, 24, 83, 72], ⟨157, true, (22609/200000)⟩⟩, ⟨.polynomial 33, [95, 8, 24, 84, 26, 82, 34], ⟨469, true, (307371/1000000)⟩⟩, ⟨.polynomial 33, [96, 9, 25, 85, 27, 83, 47], ⟨127, true, (240587/1000000)⟩⟩, ⟨.polynomial 36, [104, 84, 32, 91, 57, 55, 72], ⟨67, true, (69199/500000)⟩⟩, ⟨.polynomial 103, [35, 11, 34, 96, 106, 65, 77], ⟨79, true, (116079/1000000)⟩⟩, ⟨.polynomial 37, [31, 82, 23, 97, 99, 12, 37], ⟨126, true, (308807/1000000)⟩⟩, ⟨.polynomial 37, [32, 83, 24, 98, 100, 13, 55], ⟨479, true, (9621/40000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (9621/40000)⟩, ⟨126, true, (308807/1000000)⟩, ⟨79, true, (116079/1000000)⟩, ⟨67, true, (69199/500000)⟩, ⟨127, true, (240587/1000000)⟩, ⟨469, true, (307371/1000000)⟩, ⟨157, true, (22609/200000)⟩, ⟨257, true, (32877/200000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨479, true, (9621/40000)⟩, ⟨126, true, (308807/1000000)⟩, ⟨79, true, (116079/1000000)⟩, ⟨67, true, (69199/500000)⟩, ⟨127, true, (240587/1000000)⟩, ⟨469, true, (307371/1000000)⟩, ⟨157, true, (22609/200000)⟩, ⟨257, true, (32877/200000)⟩, ⟨47, true, (18213/100000)⟩, ⟨268, true, (32803/250000)⟩, ⟨689, true, (178597/1000000)⟩, ⟨136, true, (17843/100000)⟩, ⟨36, true, (71693/500000)⟩, ⟨789, true, (2887/15625)⟩, ⟨179, true, (6337/50000)⟩, ⟨478, true, (97711/500000)⟩, ⟨467, true, (35581/250000)⟩, ⟨267, true, (8921/62500)⟩, ⟨17, true, (67147/500000)⟩, ⟨145, true, (28747/200000)⟩, ⟨248, true, (34813/250000)⟩, ⟨234, true, (1371/10000)⟩, ⟨146, true, (82023/250000)⟩, ⟨378, true, (317107/1000000)⟩, ⟨245, true, (330871/1000000)⟩, ⟨239, true, (386379/1000000)⟩, ⟨24, true, (66143/200000)⟩, ⟨347, false, (564481/1000000)⟩, ⟨27, true, (154271/1000000)⟩, ⟨456, true, (144871/1000000)⟩, ⟨278, false, (144363/250000)⟩, ⟨146, false, (437303/1000000)⟩, ⟨579, true, (61543/500000)⟩, ⟨269, false, (218839/500000)⟩, ⟨169, true, (310051/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 34, 35, 38, 42, 44, 47, 50, 53, 54, 55, 63, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 39, [8, 18, 51], ⟨14, true, (25589/62500)⟩⟩, ⟨.polynomial 40, [9, 3, 1], ⟨49, true, (269367/500000)⟩⟩, ⟨.polynomial 104, [69, 20, 8], ⟨15, true, (340339/1000000)⟩⟩, ⟨.polynomial 42, [6, 68, 49], ⟨78, true, (162199/500000)⟩⟩, ⟨.polynomial 43, [7, 6, 49], ⟨69, true, (347477/1000000)⟩⟩, ⟨.polynomial 46, [67, 6, 27], ⟨124, true, (729899/1000000)⟩⟩, ⟨.polynomial 47, [47, 10, 57], ⟨247, false, (135727/250000)⟩⟩, ⟨.polynomial 105, [14, 11, 13], ⟨125, true, (518017/1000000)⟩⟩]
def state75 : List Endpoint := [⟨125, true, (518017/1000000)⟩, ⟨247, false, (135727/250000)⟩, ⟨124, true, (729899/1000000)⟩, ⟨69, true, (347477/1000000)⟩, ⟨78, true, (162199/500000)⟩, ⟨15, true, (340339/1000000)⟩, ⟨49, true, (269367/500000)⟩, ⟨14, true, (25589/62500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 49, [15, 68, 40], ⟨259, true, (380471/1000000)⟩⟩, ⟨.polynomial 110, [10, 42, 43], ⟨129, true, (9059/50000)⟩⟩, ⟨.polynomial 50, [27, 40, 56], ⟨268, false, (85429/250000)⟩⟩, ⟨.polynomial 51, [28, 71, 56], ⟨269, true, (10273/31250)⟩⟩, ⟨.polynomial 52, [39, 68, 28], ⟨346, false, (329157/1000000)⟩⟩, ⟨.polynomial 53, [64, 29, 62], ⟨146, true, (82081/250000)⟩⟩, ⟨.polynomial 111, [45, 19, 48], ⟨149, true, (180119/1000000)⟩⟩, ⟨.polynomial 54, [66, 30, 62], ⟨148, true, (190711/500000)⟩⟩]
def state76 : List Endpoint := [⟨148, true, (190711/500000)⟩, ⟨149, true, (180119/1000000)⟩, ⟨146, true, (82081/250000)⟩, ⟨346, false, (329157/1000000)⟩, ⟨269, true, (10273/31250)⟩, ⟨268, false, (85429/250000)⟩, ⟨129, true, (9059/50000)⟩, ⟨259, true, (380471/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 88, [65, 30, 61], ⟨169, true, (15637/50000)⟩⟩, ⟨.polynomial 58, [14], ⟨13, true, (340339/1000000)⟩⟩, ⟨.polynomial 59, [37], ⟨134, false, (171253/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [62, 25, 37, 86, 45, 43, 13], ⟨247, true, (96749/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [62, 30, 15, 85, 90, 83, 45], ⟨236, true, (3879/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [63, 34, 23, 17, 91, 84, 46], ⟨237, true, (100791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [63, 8, 23, 84, 63], ⟨126, false, (455171/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [64, 9, 24, 85, 63, 13], ⟨269, false, (435947/1000000)⟩⟩]
def state77 : List Endpoint := [⟨269, false, (435947/1000000)⟩, ⟨126, false, (455171/1000000)⟩, ⟨237, true, (100791/500000)⟩, ⟨236, true, (3879/31250)⟩, ⟨247, true, (96749/250000)⟩, ⟨134, false, (171253/200000)⟩, ⟨13, true, (340339/1000000)⟩, ⟨169, true, (15637/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [65, 10, 25, 86, 45, 82], ⟨346, true, (1953/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [66, 11, 26, 87, 16, 77, 75], ⟨569, true, (200683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 42, 43, 88, 89, 83, 49], ⟨368, true, (131389/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 32, 15, 89, 68, 12], ⟨146, false, (435647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [68, 33, 16, 90, 68], ⟨469, false, (454759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [69, 34, 17, 91, 68, 65], ⟨169, false, (661/1600)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [6, 75, 90, 47, 19, 68], ⟨278, false, (57543/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [7, 76, 91, 48, 55, 60, 83], ⟨457, true, (15481/100000)⟩⟩]
def state78 : List Endpoint := [⟨457, true, (15481/100000)⟩, ⟨278, false, (57543/100000)⟩, ⟨169, false, (661/1600)⟩, ⟨469, false, (454759/1000000)⟩, ⟨146, false, (435647/1000000)⟩, ⟨368, true, (131389/1000000)⟩, ⟨569, true, (200683/1000000)⟩, ⟨346, true, (1953/15625)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [8, 77, 92, 49, 94, 3], ⟨467, false, (120447/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,9, false⟩, [9, 78, 93, 50, 24, 7], ⟨579, true, (15497/125000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 79, 94, 51, 93, 44], ⟨789, true, (186149/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 81, 44, 52, 59, 3, 88], ⟨456, true, (72769/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [63, 52, 92, 11, 106, 62, 64], ⟨26, true, (145731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [64, 53, 93, 12, 19, 36, 55], ⟨16, true, (231573/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 87, 54, 89, 64, 107, 1], ⟨27, true, (155003/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 88, 55, 90, 38, 1], ⟨17, true, (136837/1000000)⟩⟩]
def state79 : List Endpoint := [⟨17, true, (136837/1000000)⟩, ⟨27, true, (155003/1000000)⟩, ⟨16, true, (231573/1000000)⟩, ⟨26, true, (145731/1000000)⟩, ⟨456, true, (72769/500000)⟩, ⟨789, true, (186149/1000000)⟩, ⟨579, true, (15497/125000)⟩, ⟨467, false, (120447/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 89, 56, 91, 21, 27], ⟨347, false, (560949/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 90, 57, 92, 99, 52], ⟨137, true, (93121/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [12, 87, 56, 91, 19, 81], ⟨127, false, (356539/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [13, 88, 57, 92, 44, 31], ⟨267, true, (143519/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [14, 89, 58, 93, 30, 49], ⟨467, true, (143103/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [15, 90, 59, 94, 81, 16], ⟨479, false, (177539/500000)⟩⟩, ⟨.polynomial 60, [9, 114, 108], ⟨24, true, (331731/1000000)⟩⟩, ⟨.polynomial 112, [59, 115, 22], ⟨34, true, (180689/500000)⟩⟩]
def state80 : List Endpoint := [⟨34, true, (180689/500000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨479, false, (177539/500000)⟩, ⟨467, true, (143103/1000000)⟩, ⟨267, true, (143519/1000000)⟩, ⟨127, false, (356539/1000000)⟩, ⟨137, true, (93121/500000)⟩, ⟨347, false, (560949/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨34, true, (180689/500000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨479, false, (177539/500000)⟩, ⟨467, true, (143103/1000000)⟩, ⟨267, true, (143519/1000000)⟩, ⟨127, false, (356539/1000000)⟩, ⟨137, true, (93121/500000)⟩, ⟨347, false, (560949/1000000)⟩, ⟨17, true, (136837/1000000)⟩, ⟨27, true, (155003/1000000)⟩, ⟨16, true, (231573/1000000)⟩, ⟨26, true, (145731/1000000)⟩, ⟨456, true, (72769/500000)⟩, ⟨789, true, (186149/1000000)⟩, ⟨579, true, (15497/125000)⟩, ⟨467, false, (120447/500000)⟩, ⟨457, true, (15481/100000)⟩, ⟨278, false, (57543/100000)⟩, ⟨169, false, (661/1600)⟩, ⟨469, false, (454759/1000000)⟩, ⟨146, false, (435647/1000000)⟩, ⟨368, true, (131389/1000000)⟩, ⟨569, true, (200683/1000000)⟩, ⟨269, false, (435947/1000000)⟩, ⟨126, false, (455171/1000000)⟩, ⟨237, true, (100791/500000)⟩, ⟨236, true, (3879/31250)⟩, ⟨247, true, (96749/250000)⟩, ⟨134, false, (171253/200000)⟩, ⟨13, true, (340339/1000000)⟩, ⟨169, true, (15637/50000)⟩, ⟨148, true, (190711/500000)⟩, ⟨149, true, (180119/1000000)⟩, ⟨146, true, (82081/250000)⟩, ⟨269, true, (10273/31250)⟩, ⟨125, true, (518017/1000000)⟩, ⟨247, false, (135727/250000)⟩, ⟨69, true, (347477/1000000)⟩, ⟨49, true, (269367/500000)⟩, ⟨479, true, (9621/40000)⟩, ⟨126, true, (308807/1000000)⟩, ⟨127, true, (240587/1000000)⟩, ⟨469, true, (307371/1000000)⟩, ⟨257, true, (32877/200000)⟩, ⟨47, true, (18213/100000)⟩, ⟨268, true, (32803/250000)⟩, ⟨689, true, (178597/1000000)⟩, ⟨136, true, (17843/100000)⟩, ⟨248, true, (34813/250000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 43, 46, 48, 49, 52, 53, 55, 56, 57, 58, 59, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 89, [44, 8, 65], ⟨14, true, (411967/1000000)⟩⟩, ⟨.polynomial 63, [26, 75, 69], ⟨239, true, (193791/500000)⟩⟩, ⟨.polynomial 64, [78, 77, 14], ⟨245, true, (165769/500000)⟩⟩, ⟨.polynomial 0, [79, 43, 36], ⟨124, true, (730131/1000000)⟩⟩, ⟨.polynomial 1, [80, 38, 46], ⟨249, true, (729107/1000000)⟩⟩, ⟨.polynomial 92, [48, 79, 19], ⟨259, true, (381361/1000000)⟩⟩, ⟨.polynomial 65, [10, 80, 65], ⟨269, true, (329519/1000000)⟩⟩, ⟨.polynomial 93, [11, 52, 67], ⟨278, true, (367731/1000000)⟩⟩]
def state81 : List Endpoint := [⟨278, true, (367731/1000000)⟩, ⟨269, true, (329519/1000000)⟩, ⟨259, true, (381361/1000000)⟩, ⟨249, true, (729107/1000000)⟩, ⟨124, true, (730131/1000000)⟩, ⟨245, true, (165769/500000)⟩, ⟨239, true, (193791/500000)⟩, ⟨14, true, (411967/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 94, [55, 29, 70], ⟨138, true, (402819/1000000)⟩⟩, ⟨.polynomial 67, [79, 30, 69], ⟨378, true, (317389/1000000)⟩⟩, ⟨.polynomial 95, [31, 79, 56], ⟨389, true, (201493/500000)⟩⟩, ⟨.polynomial 68, [76, 14, 74], ⟨146, true, (329103/1000000)⟩⟩, ⟨.polynomial 106, [13, 47, 95, 9, 67], ⟨25, true, (115617/500000)⟩⟩, ⟨.polynomial 72, [90, 8, 11, 61, 65], ⟨234, true, (69469/500000)⟩⟩, ⟨.polynomial 73, [15, 80, 52, 11, 68], ⟨45, true, (3734/15625)⟩⟩, ⟨.polynomial 9, [1, 46, 11, 86, 43], ⟨248, true, (14119/100000)⟩⟩]
def state82 : List Endpoint := [⟨248, true, (14119/100000)⟩, ⟨45, true, (3734/15625)⟩, ⟨234, true, (69469/500000)⟩, ⟨25, true, (115617/500000)⟩, ⟨146, true, (329103/1000000)⟩, ⟨389, true, (201493/500000)⟩, ⟨378, true, (317389/1000000)⟩, ⟨138, true, (402819/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 96, [13, 48, 12, 82, 70], ⟨145, true, (145601/1000000)⟩⟩, ⟨.polynomial 109, [16, 80, 27, 82, 37], ⟨17, true, (6869/50000)⟩⟩, ⟨.polynomial 113, [44, 6, 94, 65, 42], ⟨346, true, (25241/200000)⟩⟩, ⟨.polynomial 74, [59, 78, 12, 82, 37], ⟨267, true, (28739/200000)⟩⟩, ⟨.polynomial 75, [8, 79, 62, 83, 38], ⟨467, true, (71639/500000)⟩⟩, ⟨.polynomial 98, [48, 82, 13, 86, 26], ⟨478, true, (196863/1000000)⟩⟩, ⟨.polynomial 99, [87, 81, 61, 85, 37], ⟨179, true, (128761/1000000)⟩⟩, ⟨.polynomial 114, [17, 82, 97, 45, 46], ⟨579, true, (62083/500000)⟩⟩]
def state83 : List Endpoint := [⟨579, true, (62083/500000)⟩, ⟨179, true, (128761/1000000)⟩, ⟨478, true, (196863/1000000)⟩, ⟨467, true, (71639/500000)⟩, ⟨267, true, (28739/200000)⟩, ⟨346, true, (25241/200000)⟩, ⟨17, true, (6869/50000)⟩, ⟨145, true, (145601/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 100, [101, 61, 13, 35, 22, 103, 76], ⟨36, true, (28999/200000)⟩⟩, ⟨.polynomial 79, [88, 11, 95, 21, 31, 101, 61], ⟨136, true, (90387/500000)⟩⟩, ⟨.polynomial 80, [86, 21, 39, 102, 85, 10, 62], ⟨689, true, (22621/125000)⟩⟩, ⟨.polynomial 101, [58, 53, 18, 103, 98, 67, 55], ⟨268, true, (132583/1000000)⟩⟩, ⟨.polynomial 81, [13, 34, 44, 57, 109, 100, 79], ⟨47, true, (184527/1000000)⟩⟩, ⟨.polynomial 107, [16, 68, 110, 24, 38, 95, 87], ⟨257, true, (20871/125000)⟩⟩, ⟨.polynomial 102, [27, 7, 96, 71, 24, 95, 84], ⟨157, true, (22939/200000)⟩⟩, ⟨.polynomial 33, [107, 8, 24, 96, 26, 94, 36], ⟨469, true, (309719/1000000)⟩⟩]
def state84 : List Endpoint := [⟨469, true, (309719/1000000)⟩, ⟨157, true, (22939/200000)⟩, ⟨257, true, (20871/125000)⟩, ⟨47, true, (184527/1000000)⟩, ⟨268, true, (132583/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨136, true, (90387/500000)⟩, ⟨36, true, (28999/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨469, true, (309719/1000000)⟩, ⟨157, true, (22939/200000)⟩, ⟨257, true, (20871/125000)⟩, ⟨47, true, (184527/1000000)⟩, ⟨268, true, (132583/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨136, true, (90387/500000)⟩, ⟨36, true, (28999/200000)⟩, ⟨579, true, (62083/500000)⟩, ⟨179, true, (128761/1000000)⟩, ⟨478, true, (196863/1000000)⟩, ⟨467, true, (71639/500000)⟩, ⟨267, true, (28739/200000)⟩, ⟨346, true, (25241/200000)⟩, ⟨17, true, (6869/50000)⟩, ⟨145, true, (145601/1000000)⟩, ⟨248, true, (14119/100000)⟩, ⟨146, true, (329103/1000000)⟩, ⟨378, true, (317389/1000000)⟩, ⟨269, true, (329519/1000000)⟩, ⟨249, true, (729107/1000000)⟩, ⟨124, true, (730131/1000000)⟩, ⟨245, true, (165769/500000)⟩, ⟨239, true, (193791/500000)⟩, ⟨14, true, (411967/1000000)⟩, ⟨34, true, (180689/500000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨479, false, (177539/500000)⟩, ⟨347, false, (560949/1000000)⟩, ⟨27, true, (155003/1000000)⟩, ⟨456, true, (72769/500000)⟩, ⟨789, true, (186149/1000000)⟩, ⟨278, false, (57543/100000)⟩, ⟨469, false, (454759/1000000)⟩, ⟨146, false, (435647/1000000)⟩, ⟨269, false, (435947/1000000)⟩, ⟨126, false, (455171/1000000)⟩, ⟨134, false, (171253/200000)⟩, ⟨13, true, (340339/1000000)⟩, ⟨169, true, (15637/50000)⟩, ⟨479, true, (9621/40000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34, 39, 41, 44, 45, 49, 51, 52, 55, 56, 60, 61, 62, 71, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 33, [68, 9, 19, 57, 20, 55, 33], ⟨127, true, (9713/40000)⟩⟩, ⟨.polynomial 115, [26, 56, 25, 63, 39, 12, 38], ⟨67, true, (70471/500000)⟩⟩, ⟨.polynomial 103, [28, 11, 26, 68, 77, 42, 49], ⟨79, true, (23593/200000)⟩⟩, ⟨.polynomial 37, [24, 54, 20, 69, 71, 12, 30], ⟨126, true, (19447/62500)⟩⟩, ⟨.polynomial 37, [25, 55, 21, 70, 72, 13, 40], ⟨479, true, (242729/1000000)⟩⟩, ⟨.polynomial 116, [12, 79, 18], ⟨34, true, (1821/5000)⟩⟩, ⟨.polynomial 39, [9, 20, 63], ⟨14, true, (414907/1000000)⟩⟩, ⟨.polynomial 40, [10, 4, 2], ⟨49, true, (545221/1000000)⟩⟩]
def state85 : List Endpoint := [⟨49, true, (545221/1000000)⟩, ⟨14, true, (414907/1000000)⟩, ⟨34, true, (1821/5000)⟩, ⟨479, true, (242729/1000000)⟩, ⟨126, true, (19447/62500)⟩, ⟨79, true, (23593/200000)⟩, ⟨67, true, (70471/500000)⟩, ⟨127, true, (9713/40000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 104, [81, 22, 9], ⟨15, true, (13803/40000)⟩⟩, ⟨.polynomial 42, [7, 80, 61], ⟨78, true, (163471/500000)⟩⟩, ⟨.polynomial 43, [8, 7, 61], ⟨69, true, (351907/1000000)⟩⟩, ⟨.polynomial 47, [58, 10, 68], ⟨247, false, (54067/100000)⟩⟩, ⟨.polynomial 105, [14, 11, 13], ⟨125, true, (65561/125000)⟩⟩, ⟨.polynomial 49, [15, 79, 21], ⟨259, true, (192067/500000)⟩⟩, ⟨.polynomial 110, [10, 49, 53], ⟨129, true, (37589/200000)⟩⟩, ⟨.polynomial 50, [27, 47, 67], ⟨268, false, (67747/200000)⟩⟩]
def state86 : List Endpoint := [⟨268, false, (67747/200000)⟩, ⟨129, true, (37589/200000)⟩, ⟨259, true, (192067/500000)⟩, ⟨125, true, (65561/125000)⟩, ⟨247, false, (54067/100000)⟩, ⟨69, true, (351907/1000000)⟩, ⟨78, true, (163471/500000)⟩, ⟨15, true, (13803/40000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 51, [28, 82, 67], ⟨269, true, (65939/200000)⟩⟩, ⟨.polynomial 52, [45, 79, 28], ⟨346, false, (324671/1000000)⟩⟩, ⟨.polynomial 53, [75, 29, 73], ⟨146, true, (164639/500000)⟩⟩, ⟨.polynomial 111, [53, 19, 58], ⟨149, true, (46703/250000)⟩⟩, ⟨.polynomial 54, [77, 30, 73], ⟨148, true, (382863/1000000)⟩⟩, ⟨.polynomial 88, [76, 30, 72], ⟨169, true, (314761/1000000)⟩⟩, ⟨.polynomial 58, [13], ⟨13, true, (13803/40000)⟩⟩, ⟨.polynomial 59, [38], ⟨134, false, (854399/1000000)⟩⟩]
def state87 : List Endpoint := [⟨134, false, (854399/1000000)⟩, ⟨13, true, (13803/40000)⟩, ⟨169, true, (314761/1000000)⟩, ⟨148, true, (382863/1000000)⟩, ⟨149, true, (46703/250000)⟩, ⟨146, true, (164639/500000)⟩, ⟨346, false, (324671/1000000)⟩, ⟨269, true, (65939/200000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [72, 29, 13, 95, 100, 93, 47], ⟨236, true, (3883/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [73, 56, 22, 15, 101, 94, 48], ⟨237, true, (101441/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [73, 7, 22, 94, 73], ⟨126, false, (454217/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [74, 8, 23, 95, 73, 12], ⟨269, false, (17371/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [75, 9, 24, 96, 14, 86, 84], ⟨569, true, (50593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [17, 40, 41, 97, 98, 92, 47], ⟨368, true, (32899/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [76, 30, 13, 98, 77, 10], ⟨146, false, (216989/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [77, 31, 14, 99, 77], ⟨469, false, (2269/5000)⟩⟩]
def state88 : List Endpoint := [⟨469, false, (2269/5000)⟩, ⟨146, false, (216989/500000)⟩, ⟨368, true, (32899/250000)⟩, ⟨569, true, (50593/250000)⟩, ⟨269, false, (17371/40000)⟩, ⟨126, false, (454217/1000000)⟩, ⟨237, true, (101441/500000)⟩, ⟨236, true, (3883/31250)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [78, 32, 15, 100, 77, 74], ⟨169, false, (206561/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [5, 84, 99, 45, 17, 77], ⟨278, false, (8963/15625)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 85, 100, 46, 56, 64, 92], ⟨457, true, (155333/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [7, 86, 101, 47, 103, 3], ⟨467, false, (119761/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,9, false⟩, [8, 87, 102, 48, 22, 7], ⟨579, true, (157/1250)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 88, 103, 49, 102, 42], ⟨789, true, (93687/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 90, 42, 50, 60, 3, 97], ⟨456, true, (146079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [67, 50, 101, 52, 115, 65, 68], ⟨26, true, (146529/1000000)⟩⟩]
def state89 : List Endpoint := [⟨26, true, (146529/1000000)⟩, ⟨456, true, (146079/1000000)⟩, ⟨789, true, (93687/500000)⟩, ⟨579, true, (157/1250)⟩, ⟨467, false, (119761/500000)⟩, ⟨457, true, (155333/1000000)⟩, ⟨278, false, (8963/15625)⟩, ⟨169, false, (206561/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨26, true, (146529/1000000)⟩, ⟨456, true, (146079/1000000)⟩, ⟨789, true, (93687/500000)⟩, ⟨579, true, (157/1250)⟩, ⟨467, false, (119761/500000)⟩, ⟨457, true, (155333/1000000)⟩, ⟨278, false, (8963/15625)⟩, ⟨169, false, (206561/500000)⟩, ⟨469, false, (2269/5000)⟩, ⟨146, false, (216989/500000)⟩, ⟨368, true, (32899/250000)⟩, ⟨569, true, (50593/250000)⟩, ⟨269, false, (17371/40000)⟩, ⟨126, false, (454217/1000000)⟩, ⟨237, true, (101441/500000)⟩, ⟨236, true, (3883/31250)⟩, ⟨134, false, (854399/1000000)⟩, ⟨13, true, (13803/40000)⟩, ⟨169, true, (314761/1000000)⟩, ⟨148, true, (382863/1000000)⟩, ⟨149, true, (46703/250000)⟩, ⟨146, true, (164639/500000)⟩, ⟨346, false, (324671/1000000)⟩, ⟨269, true, (65939/200000)⟩, ⟨125, true, (65561/125000)⟩, ⟨247, false, (54067/100000)⟩, ⟨69, true, (351907/1000000)⟩, ⟨49, true, (545221/1000000)⟩, ⟨14, true, (414907/1000000)⟩, ⟨34, true, (1821/5000)⟩, ⟨479, true, (242729/1000000)⟩, ⟨126, true, (19447/62500)⟩, ⟨127, true, (9713/40000)⟩, ⟨469, true, (309719/1000000)⟩, ⟨257, true, (20871/125000)⟩, ⟨47, true, (184527/1000000)⟩, ⟨689, true, (22621/125000)⟩, ⟨136, true, (90387/500000)⟩, ⟨179, true, (128761/1000000)⟩, ⟨467, true, (71639/500000)⟩, ⟨346, true, (25241/200000)⟩, ⟨17, true, (6869/50000)⟩, ⟨248, true, (14119/100000)⟩, ⟨24, true, (331731/1000000)⟩, ⟨347, false, (560949/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 32, 33, 34, 35, 36, 39, 40, 42, 43, 45, 46, 49, 51, 53, 54, 56, 66, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [44, 39, 66, 40, 17, 28, 41], ⟨16, true, (5911/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 60, 40, 62, 44, 80, 1], ⟨27, true, (15563/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 61, 41, 63, 30, 1], ⟨17, true, (139581/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [12, 62, 42, 64, 19, 25], ⟨347, false, (278893/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [13, 63, 43, 65, 72, 41], ⟨137, true, (187461/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [12, 60, 43, 64, 18, 54], ⟨127, false, (356201/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [13, 61, 44, 65, 37, 29], ⟨267, true, (18033/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [14, 62, 45, 66, 28, 40], ⟨467, true, (143847/1000000)⟩⟩]
def state90 : List Endpoint := [⟨467, true, (143847/1000000)⟩, ⟨267, true, (18033/125000)⟩, ⟨127, false, (356201/1000000)⟩, ⟨137, true, (187461/1000000)⟩, ⟨347, false, (278893/500000)⟩, ⟨17, true, (139581/1000000)⟩, ⟨27, true, (15563/100000)⟩, ⟨16, true, (5911/25000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [15, 63, 46, 67, 54, 16], ⟨479, false, (1419/4000)⟩⟩, ⟨.polynomial 60, [9, 87, 81], ⟨24, true, (332529/1000000)⟩⟩, ⟨.polynomial 89, [45, 7, 71], ⟨14, true, (104277/250000)⟩⟩, ⟨.polynomial 63, [25, 81, 75], ⟨239, true, (194441/500000)⟩⟩, ⟨.polynomial 64, [84, 83, 13], ⟨245, true, (332079/1000000)⟩⟩, ⟨.polynomial 0, [85, 44, 34], ⟨124, true, (73343/100000)⟩⟩, ⟨.polynomial 1, [86, 37, 47], ⟨249, true, (366207/500000)⟩⟩, ⟨.polynomial 92, [49, 85, 18], ⟨259, true, (12049/31250)⟩⟩]
def state91 : List Endpoint := [⟨259, true, (12049/31250)⟩, ⟨249, true, (366207/500000)⟩, ⟨124, true, (73343/100000)⟩, ⟨245, true, (332079/1000000)⟩, ⟨239, true, (194441/500000)⟩, ⟨14, true, (104277/250000)⟩, ⟨24, true, (332529/1000000)⟩, ⟨479, false, (1419/4000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 65, [9, 86, 71], ⟨269, true, (41283/125000)⟩⟩, ⟨.polynomial 94, [54, 27, 75], ⟨138, true, (40537/100000)⟩⟩, ⟨.polynomial 67, [84, 28, 74], ⟨378, true, (79399/250000)⟩⟩, ⟨.polynomial 95, [29, 84, 55], ⟨389, true, (101391/250000)⟩⟩, ⟨.polynomial 68, [81, 12, 79], ⟨146, true, (329847/1000000)⟩⟩, ⟨.polynomial 106, [11, 45, 100, 8, 72], ⟨25, true, (117109/500000)⟩⟩, ⟨.polynomial 72, [95, 7, 10, 64, 70], ⟨234, true, (28071/200000)⟩⟩, ⟨.polynomial 73, [13, 85, 50, 10, 73], ⟨45, true, (241851/1000000)⟩⟩]
def state92 : List Endpoint := [⟨45, true, (241851/1000000)⟩, ⟨234, true, (28071/200000)⟩, ⟨25, true, (117109/500000)⟩, ⟨146, true, (329847/1000000)⟩, ⟨389, true, (101391/250000)⟩, ⟨378, true, (79399/250000)⟩, ⟨138, true, (40537/100000)⟩, ⟨269, true, (41283/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 9, [1, 43, 10, 91, 40], ⟨248, true, (71363/500000)⟩⟩, ⟨.polynomial 96, [12, 45, 11, 87, 75], ⟨145, true, (74299/500000)⟩⟩, ⟨.polynomial 109, [15, 85, 25, 87, 35], ⟨17, true, (140053/1000000)⟩⟩, ⟨.polynomial 113, [42, 6, 99, 64, 40], ⟨346, true, (63623/500000)⟩⟩, ⟨.polynomial 74, [59, 83, 11, 87, 35], ⟨267, true, (18049/125000)⟩⟩, ⟨.polynomial 75, [8, 84, 62, 88, 36], ⟨467, true, (5759/40000)⟩⟩, ⟨.polynomial 99, [91, 85, 60, 89, 34], ⟨179, true, (65177/500000)⟩⟩, ⟨.polynomial 114, [15, 86, 101, 42, 43], ⟨579, true, (125907/1000000)⟩⟩]
def state93 : List Endpoint := [⟨579, true, (125907/1000000)⟩, ⟨179, true, (65177/500000)⟩, ⟨467, true, (5759/40000)⟩, ⟨267, true, (18049/125000)⟩, ⟨346, true, (63623/500000)⟩, ⟨17, true, (140053/1000000)⟩, ⟨145, true, (74299/500000)⟩, ⟨248, true, (71363/500000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 100, [105, 58, 12, 32, 20, 107, 80], ⟨36, true, (146401/1000000)⟩⟩, ⟨.polynomial 79, [92, 10, 99, 19, 28, 105, 58], ⟨136, true, (182543/1000000)⟩⟩, ⟨.polynomial 80, [90, 19, 36, 106, 89, 9, 59], ⟨689, true, (182761/1000000)⟩⟩, ⟨.polynomial 101, [54, 50, 17, 107, 102, 66, 51], ⟨268, true, (16709/125000)⟩⟩, ⟨.polynomial 81, [12, 31, 41, 53, 113, 104, 83], ⟨47, true, (186517/1000000)⟩⟩, ⟨.polynomial 107, [15, 67, 114, 22, 35, 99, 91], ⟨257, true, (84453/500000)⟩⟩, ⟨.polynomial 102, [25, 7, 100, 70, 22, 99, 88], ⟨157, true, (58031/500000)⟩⟩, ⟨.polynomial 33, [111, 8, 22, 100, 24, 98, 33], ⟨469, true, (155743/500000)⟩⟩]
def state94 : List Endpoint := [⟨469, true, (155743/500000)⟩, ⟨157, true, (58031/500000)⟩, ⟨257, true, (84453/500000)⟩, ⟨47, true, (186517/1000000)⟩, ⟨268, true, (16709/125000)⟩, ⟨689, true, (182761/1000000)⟩, ⟨136, true, (182543/1000000)⟩, ⟨36, true, (146401/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def kept95 : List Endpoint := [⟨469, true, (155743/500000)⟩, ⟨157, true, (58031/500000)⟩, ⟨257, true, (84453/500000)⟩, ⟨47, true, (186517/1000000)⟩, ⟨268, true, (16709/125000)⟩, ⟨689, true, (182761/1000000)⟩, ⟨136, true, (182543/1000000)⟩, ⟨36, true, (146401/1000000)⟩, ⟨579, true, (125907/1000000)⟩, ⟨179, true, (65177/500000)⟩, ⟨467, true, (5759/40000)⟩, ⟨267, true, (18049/125000)⟩, ⟨346, true, (63623/500000)⟩, ⟨17, true, (140053/1000000)⟩, ⟨145, true, (74299/500000)⟩, ⟨146, true, (329847/1000000)⟩, ⟨378, true, (79399/250000)⟩, ⟨269, true, (41283/125000)⟩, ⟨249, true, (366207/500000)⟩, ⟨124, true, (73343/100000)⟩, ⟨245, true, (332079/1000000)⟩, ⟨239, true, (194441/500000)⟩, ⟨14, true, (104277/250000)⟩, ⟨24, true, (332529/1000000)⟩, ⟨479, false, (1419/4000)⟩, ⟨347, false, (278893/500000)⟩, ⟨27, true, (15563/100000)⟩, ⟨456, true, (146079/1000000)⟩, ⟨789, true, (93687/500000)⟩, ⟨278, false, (8963/15625)⟩, ⟨469, false, (2269/5000)⟩, ⟨146, false, (216989/500000)⟩, ⟨269, false, (17371/40000)⟩, ⟨126, false, (454217/1000000)⟩, ⟨134, false, (854399/1000000)⟩, ⟨13, true, (13803/40000)⟩, ⟨169, true, (314761/1000000)⟩, ⟨34, true, (1821/5000)⟩, ⟨479, true, (242729/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked95 : references state94 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 21, 23, 25, 26, 27, 28, 29, 30, 31, 36, 38, 41, 42, 46, 48, 49, 52, 53, 56, 57, 58, 69, 70, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept95 := by decide +kernel

def steps95 : List Step := [⟨.polynomial 33, [65, 9, 17, 55, 18, 53, 30], ⟨127, true, (48899/200000)⟩⟩, ⟨.polynomial 115, [38, 54, 23, 60, 36, 11, 35], ⟨67, true, (17899/125000)⟩⟩, ⟨.polynomial 103, [25, 11, 24, 65, 74, 40, 47], ⟨79, true, (59733/500000)⟩⟩, ⟨.polynomial 37, [22, 52, 18, 66, 68, 12, 27], ⟨126, true, (156459/500000)⟩⟩, ⟨.polynomial 37, [23, 53, 19, 67, 69, 13, 37], ⟨479, true, (244393/1000000)⟩⟩, ⟨.polynomial 116, [12, 76, 17], ⟨34, true, (366647/1000000)⟩⟩, ⟨.polynomial 39, [9, 19, 61], ⟨14, true, (41957/100000)⟩⟩, ⟨.polynomial 40, [10, 4, 2], ⟨49, true, (68797/125000)⟩⟩]
def state95 : List Endpoint := [⟨49, true, (68797/125000)⟩, ⟨14, true, (41957/100000)⟩, ⟨34, true, (366647/1000000)⟩, ⟨479, true, (244393/1000000)⟩, ⟨126, true, (156459/500000)⟩, ⟨79, true, (59733/500000)⟩, ⟨67, true, (17899/125000)⟩, ⟨127, true, (48899/200000)⟩] ++ kept95
theorem checked95 : replayWithCorners facts clauses kept95 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 104, [78, 21, 9], ⟨15, true, (69823/200000)⟩⟩, ⟨.polynomial 42, [7, 77, 59], ⟨78, true, (41149/125000)⟩⟩, ⟨.polynomial 43, [8, 7, 59], ⟨69, true, (177829/500000)⟩⟩, ⟨.polynomial 46, [76, 7, 26], ⟨124, true, (147153/200000)⟩⟩, ⟨.polynomial 47, [57, 11, 67], ⟨247, false, (539/1000)⟩⟩, ⟨.polynomial 105, [15, 12, 14], ⟨125, true, (529463/1000000)⟩⟩, ⟨.polynomial 49, [16, 77, 22], ⟨259, true, (387813/1000000)⟩⟩, ⟨.polynomial 110, [11, 47, 51], ⟨129, true, (48351/250000)⟩⟩]
def state96 : List Endpoint := [⟨129, true, (48351/250000)⟩, ⟨259, true, (387813/1000000)⟩, ⟨125, true, (529463/1000000)⟩, ⟨247, false, (539/1000)⟩, ⟨124, true, (147153/200000)⟩, ⟨69, true, (177829/500000)⟩, ⟨78, true, (41149/125000)⟩, ⟨15, true, (69823/200000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 50, [27, 45, 66], ⟨268, false, (4203/12500)⟩⟩, ⟨.polynomial 51, [28, 80, 66], ⟨269, true, (41299/125000)⟩⟩, ⟨.polynomial 53, [73, 28, 71], ⟨146, true, (13199/40000)⟩⟩, ⟨.polynomial 111, [50, 19, 55], ⟨149, true, (192269/1000000)⟩⟩, ⟨.polynomial 58, [11], ⟨13, true, (69823/200000)⟩⟩, ⟨.polynomial 59, [35], ⟨134, false, (425701/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,4, false⟩, [69, 23, 35, 92, 45, 42, 10], ⟨247, true, (194521/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 28, 12, 91, 96, 89, 44], ⟨236, true, (62197/500000)⟩⟩]
def state97 : List Endpoint := [⟨236, true, (62197/500000)⟩, ⟨247, true, (194521/500000)⟩, ⟨134, false, (425701/500000)⟩, ⟨13, true, (69823/200000)⟩, ⟨149, true, (192269/1000000)⟩, ⟨146, true, (13199/40000)⟩, ⟨269, true, (41299/125000)⟩, ⟨268, false, (4203/12500)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,3, false⟩, [70, 52, 21, 14, 97, 90, 45], ⟨237, true, (102063/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [70, 6, 21, 90, 70], ⟨126, false, (5669/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [71, 7, 22, 91, 70, 10], ⟨269, false, (216499/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [72, 8, 23, 92, 12, 83, 81], ⟨569, true, (50997/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [15, 38, 39, 93, 94, 88, 44], ⟨368, true, (16469/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [73, 29, 11, 94, 74, 9], ⟨146, false, (216351/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [74, 30, 12, 95, 74], ⟨469, false, (453103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [75, 31, 13, 96, 74, 71], ⟨169, false, (1291/3125)⟩⟩]
def state98 : List Endpoint := [⟨169, false, (1291/3125)⟩, ⟨469, false, (453103/1000000)⟩, ⟨146, false, (216351/500000)⟩, ⟨368, true, (16469/125000)⟩, ⟨569, true, (50997/250000)⟩, ⟨269, false, (216499/500000)⟩, ⟨126, false, (5669/12500)⟩, ⟨237, true, (102063/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨169, false, (1291/3125)⟩, ⟨469, false, (453103/1000000)⟩, ⟨146, false, (216351/500000)⟩, ⟨368, true, (16469/125000)⟩, ⟨569, true, (50997/250000)⟩, ⟨269, false, (216499/500000)⟩, ⟨126, false, (5669/12500)⟩, ⟨237, true, (102063/500000)⟩, ⟨236, true, (62197/500000)⟩, ⟨247, true, (194521/500000)⟩, ⟨134, false, (425701/500000)⟩, ⟨13, true, (69823/200000)⟩, ⟨146, true, (13199/40000)⟩, ⟨269, true, (41299/125000)⟩, ⟨268, false, (4203/12500)⟩, ⟨259, true, (387813/1000000)⟩, ⟨125, true, (529463/1000000)⟩, ⟨49, true, (68797/125000)⟩, ⟨14, true, (41957/100000)⟩, ⟨34, true, (366647/1000000)⟩, ⟨479, true, (244393/1000000)⟩, ⟨126, true, (156459/500000)⟩, ⟨127, true, (48899/200000)⟩, ⟨469, true, (155743/500000)⟩, ⟨257, true, (84453/500000)⟩, ⟨47, true, (186517/1000000)⟩, ⟨268, true, (16709/125000)⟩, ⟨689, true, (182761/1000000)⟩, ⟨136, true, (182543/1000000)⟩, ⟨179, true, (65177/500000)⟩, ⟨467, true, (5759/40000)⟩, ⟨267, true, (18049/125000)⟩, ⟨346, true, (63623/500000)⟩, ⟨17, true, (140053/1000000)⟩, ⟨245, true, (332079/1000000)⟩, ⟨24, true, (332529/1000000)⟩, ⟨347, false, (278893/500000)⟩, ⟨27, true, (15563/100000)⟩, ⟨456, true, (146079/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 24, 25, 26, 27, 28, 31, 32, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 52, 55, 57, 58, 59, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 2,8, true⟩, [5, 47, 60, 31, 14, 42], ⟨278, false, (572203/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [6, 48, 61, 32, 35, 39, 54], ⟨457, true, (623/4000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [7, 49, 62, 33, 64, 3], ⟨467, false, (59623/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,9, false⟩, [8, 50, 63, 34, 18, 7], ⟨579, true, (127107/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [9, 51, 64, 35, 63, 31], ⟨789, true, (23539/125000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [4, 53, 31, 36, 39, 3, 59], ⟨456, true, (36629/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [42, 36, 62, 38, 76, 41, 43], ⟨26, true, (18403/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [43, 37, 63, 39, 18, 25, 40], ⟨16, true, (240619/1000000)⟩⟩]
def state99 : List Endpoint := [⟨16, true, (240619/1000000)⟩, ⟨26, true, (18403/125000)⟩, ⟨456, true, (36629/250000)⟩, ⟨789, true, (23539/125000)⟩, ⟨579, true, (127107/1000000)⟩, ⟨467, false, (59623/250000)⟩, ⟨457, true, (623/4000)⟩, ⟨278, false, (572203/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [10, 59, 38, 60, 43, 77, 1], ⟨27, true, (31227/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [11, 60, 39, 61, 27, 1], ⟨17, true, (141893/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [12, 61, 40, 62, 68, 38], ⟨137, true, (94197/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [11, 58, 40, 62, 17, 54], ⟨127, false, (71189/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [12, 59, 41, 63, 33, 25], ⟨267, true, (144819/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [13, 60, 42, 64, 25, 36], ⟨467, true, (144403/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [14, 61, 43, 65, 54, 15], ⟨479, false, (354503/1000000)⟩⟩, ⟨.polynomial 60, [8, 83, 77], ⟨24, true, (41653/125000)⟩⟩]
def state100 : List Endpoint := [⟨24, true, (41653/125000)⟩, ⟨479, false, (354503/1000000)⟩, ⟨467, true, (144403/1000000)⟩, ⟨267, true, (144819/1000000)⟩, ⟨127, false, (71189/200000)⟩, ⟨137, true, (94197/500000)⟩, ⟨17, true, (141893/1000000)⟩, ⟨27, true, (31227/200000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 89, [41, 6, 68], ⟨14, true, (42141/100000)⟩⟩, ⟨.polynomial 62, [9, 82, 67], ⟨18, true, (426619/1000000)⟩⟩, ⟨.polynomial 63, [25, 78, 73], ⟨239, true, (195063/500000)⟩⟩, ⟨.polynomial 64, [81, 80, 13], ⟨245, true, (83129/250000)⟩⟩, ⟨.polynomial 0, [82, 41, 32], ⟨124, true, (735893/1000000)⟩⟩, ⟨.polynomial 1, [83, 34, 44], ⟨249, true, (367439/500000)⟩⟩, ⟨.polynomial 92, [46, 82, 18], ⟨259, true, (389013/1000000)⟩⟩, ⟨.polynomial 65, [10, 83, 70], ⟨269, true, (330819/1000000)⟩⟩]
def state101 : List Endpoint := [⟨269, true, (330819/1000000)⟩, ⟨259, true, (389013/1000000)⟩, ⟨249, true, (367439/500000)⟩, ⟨124, true, (735893/1000000)⟩, ⟨245, true, (83129/250000)⟩, ⟨239, true, (195063/500000)⟩, ⟨18, true, (426619/1000000)⟩, ⟨14, true, (42141/100000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨269, true, (330819/1000000)⟩, ⟨259, true, (389013/1000000)⟩, ⟨249, true, (367439/500000)⟩, ⟨124, true, (735893/1000000)⟩, ⟨245, true, (83129/250000)⟩, ⟨239, true, (195063/500000)⟩, ⟨18, true, (426619/1000000)⟩, ⟨14, true, (42141/100000)⟩, ⟨24, true, (41653/125000)⟩, ⟨479, false, (354503/1000000)⟩, ⟨467, true, (144403/1000000)⟩, ⟨267, true, (144819/1000000)⟩, ⟨127, false, (71189/200000)⟩, ⟨137, true, (94197/500000)⟩, ⟨27, true, (31227/200000)⟩, ⟨789, true, (23539/125000)⟩, ⟨467, false, (59623/250000)⟩, ⟨457, true, (623/4000)⟩, ⟨169, false, (1291/3125)⟩, ⟨469, false, (453103/1000000)⟩, ⟨368, true, (16469/125000)⟩, ⟨126, false, (5669/12500)⟩, ⟨236, true, (62197/500000)⟩, ⟨247, true, (194521/500000)⟩, ⟨134, false, (425701/500000)⟩, ⟨13, true, (69823/200000)⟩, ⟨125, true, (529463/1000000)⟩, ⟨49, true, (68797/125000)⟩, ⟨34, true, (366647/1000000)⟩, ⟨479, true, (244393/1000000)⟩, ⟨126, true, (156459/500000)⟩, ⟨127, true, (48899/200000)⟩, ⟨469, true, (155743/500000)⟩, ⟨268, true, (16709/125000)⟩, ⟨136, true, (182543/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨49, false, (10402022333/12600200000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 21, 22, 24, 25, 27, 30, 32, 33, 34, 35, 40, 41, 43, 44, 45, 46, 47, 50, 52, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 93, [11, 33, 43], ⟨278, true, (371491/1000000)⟩⟩, ⟨.polynomial 67, [50, 21, 44], ⟨378, true, (39719/125000)⟩⟩, ⟨.polynomial 68, [48, 12, 47], ⟨146, true, (330403/1000000)⟩⟩, ⟨.polynomial 106, [11, 29, 63, 7, 43], ⟨25, true, (236571/1000000)⟩⟩, ⟨.polynomial 73, [12, 51, 31, 8, 43], ⟨45, true, (244153/1000000)⟩⟩, ⟨.polynomial 113, [27, 2, 59, 39, 26], ⟨346, true, (128057/1000000)⟩⟩, ⟨.polynomial 74, [36, 48, 6, 51, 24], ⟨267, true, (28983/200000)⟩⟩, ⟨.polynomial 75, [4, 49, 39, 52, 25], ⟨467, true, (144499/1000000)⟩⟩]
def state102 : List Endpoint := [⟨467, true, (144499/1000000)⟩, ⟨267, true, (28983/200000)⟩, ⟨346, true, (128057/1000000)⟩, ⟨45, true, (244153/1000000)⟩, ⟨25, true, (236571/1000000)⟩, ⟨146, true, (330403/1000000)⟩, ⟨378, true, (39719/125000)⟩, ⟨278, true, (371491/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 98, [31, 52, 7, 54, 20], ⟨478, true, (198709/1000000)⟩⟩, ⟨.polynomial 99, [55, 51, 38, 54, 25], ⟨179, true, (65783/500000)⟩⟩, ⟨.polynomial 81, [5, 23, 27, 35, 69, 61, 47], ⟨47, true, (188151/1000000)⟩⟩, ⟨.polynomial 107, [7, 40, 70, 13, 25, 58, 52], ⟨257, true, (170409/1000000)⟩⟩, ⟨.polynomial 102, [16, 2, 59, 43, 13, 58, 51], ⟨157, true, (11713/100000)⟩⟩, ⟨.polynomial 33, [67, 3, 13, 59, 15, 58, 25], ⟨469, true, (19551/62500)⟩⟩, ⟨.polynomial 33, [68, 4, 14, 60, 16, 59, 33], ⟨127, true, (245739/1000000)⟩⟩, ⟨.polynomial 115, [43, 60, 22, 64, 40, 7, 39], ⟨67, true, (36333/250000)⟩⟩]
def state103 : List Endpoint := [⟨67, true, (36333/250000)⟩, ⟨127, true, (245739/1000000)⟩, ⟨469, true, (19551/62500)⟩, ⟨157, true, (11713/100000)⟩, ⟨257, true, (170409/1000000)⟩, ⟨47, true, (188151/1000000)⟩, ⟨179, true, (65783/500000)⟩, ⟨478, true, (198709/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def kept104 : List Endpoint := [⟨67, true, (36333/250000)⟩, ⟨127, true, (245739/1000000)⟩, ⟨469, true, (19551/62500)⟩, ⟨157, true, (11713/100000)⟩, ⟨257, true, (170409/1000000)⟩, ⟨47, true, (188151/1000000)⟩, ⟨179, true, (65783/500000)⟩, ⟨478, true, (198709/1000000)⟩, ⟨467, true, (144499/1000000)⟩, ⟨267, true, (28983/200000)⟩, ⟨346, true, (128057/1000000)⟩, ⟨146, true, (330403/1000000)⟩, ⟨378, true, (39719/125000)⟩, ⟨269, true, (330819/1000000)⟩, ⟨124, true, (735893/1000000)⟩, ⟨239, true, (195063/500000)⟩, ⟨18, true, (426619/1000000)⟩, ⟨14, true, (42141/100000)⟩, ⟨24, true, (41653/125000)⟩, ⟨479, false, (354503/1000000)⟩, ⟨789, true, (23539/125000)⟩, ⟨126, false, (5669/12500)⟩, ⟨479, true, (244393/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨149, false, (7195413007/15625000000)⟩, ⟨129, false, (14479965837/31250000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked104 : references state103 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 19, 21, 22, 23, 24, 25, 31, 37, 45, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept104 := by decide +kernel

def steps104 : List Step := [⟨.polynomial 103, [18, 6, 17, 37, 44, 22, 27], ⟨79, true, (120663/1000000)⟩⟩, ⟨.polynomial 37, [15, 29, 12, 38, 39, 7, 20], ⟨126, true, (157123/500000)⟩⟩, ⟨.polynomial 37, [16, 30, 13, 39, 40, 8, 23], ⟨479, true, (61409/250000)⟩⟩, ⟨.polynomial 40, [8, 2, 0], ⟨49, true, (11089/20000)⟩⟩, ⟨.polynomial 42, [4, 45, 33], ⟨78, true, (82833/250000)⟩⟩, ⟨.polynomial 46, [43, 3, 16], ⟨124, true, (737649/1000000)⟩⟩, ⟨.polynomial 48, [44, 19, 8], ⟨249, true, (147327/200000)⟩⟩, ⟨.polynomial 105, [11, 8, 10], ⟨125, true, (266639/500000)⟩⟩]
def state104 : List Endpoint := [⟨125, true, (266639/500000)⟩, ⟨249, true, (147327/200000)⟩, ⟨124, true, (737649/1000000)⟩, ⟨78, true, (82833/250000)⟩, ⟨49, true, (11089/20000)⟩, ⟨479, true, (61409/250000)⟩, ⟨126, true, (157123/500000)⟩, ⟨79, true, (120663/1000000)⟩] ++ kept104
theorem checked104 : replayWithCorners facts clauses kept104 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 51, [17, 45, 36], ⟨269, true, (66183/200000)⟩⟩, ⟨.polynomial 53, [41, 17, 40], ⟨146, true, (330499/1000000)⟩⟩, ⟨.polynomial 54, [42, 17, 40], ⟨148, true, (384709/1000000)⟩⟩, ⟨.polynomial 117, [41, 17, 31], ⟨189, true, (206439/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [38, 14, 3, 50, 38], ⟨469, false, (22629/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [39, 15, 4, 51, 38, 37], ⟨169, false, (206559/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [0, 42, 20, 45, 38, 1], ⟨479, false, (70863/200000)⟩⟩]
def state105 : List Endpoint := [⟨479, false, (70863/200000)⟩, ⟨169, false, (206559/500000)⟩, ⟨469, false, (22629/50000)⟩, ⟨189, true, (206439/500000)⟩, ⟨148, true, (384709/1000000)⟩, ⟨146, true, (330499/1000000)⟩, ⟨269, true, (66183/200000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-426619/1000000),[])]
def factor1 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-11089/20000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-195063/500000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-147327/200000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-737649/1000000),[])]
def factor5 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-266639/500000),[])]
def factor6 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-384709/1000000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-206439/500000),[])]
def factor8 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-128057/1000000),[])]
def factor10 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-330499/1000000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-82833/250000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-245739/1000000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-66183/200000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-61409/250000),[])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation16
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation16
def factor16 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (1,6,8,9) [7] false
end CoordinateRelation17
def factor17 : Polynomial := [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[10, 13]), (-1,[11, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation18
def terms : SignedPoly := earSupportTerms (9,7,3,8,4) true (34421689/25000000)
end CoordinateRelation18
def factor18 : Polynomial := [((12781907/12500000),[10, 13]), ((70863/200000),[3, 10]), ((-12781907/12500000),[13]), ((-12781907/12500000),[11, 12]), ((-70863/200000),[11]), ((12781907/12500000),[3, 12]), ((-34421689/25000000),[3, 8]), ((34421689/25000000),[9]), ((-34421689/25000000),[9, 10]), ((34421689/25000000),[8, 11])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-347/500),[])]
def factor20 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor33 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-39719/125000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (426619/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((426619/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (11089/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((11089/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (195063/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((195063/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (147327/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((147327/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (737649/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((737649/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (266639/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((266639/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (384709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((384709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (206439/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((206439/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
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
  · have he := hb (⟨346, true, (128057/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((128057/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (330499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((330499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (82833/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((82833/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (245739/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((245739/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (66183/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((66183/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (61409/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((61409/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation16.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation16.rel.index facts true).getD [] = (CoordinateRelation16.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation16.rel.terms) hs (by decide +kernel) hr
    unfold factor16
    norm_num [CoordinateRelation16.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (1,6,8,9) [7] false (by decide +kernel)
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
  · have hr := ear_support_clause hs 9 7 3 8 4 true (3049/10000) (1409/2500) (3049/10000) (34421689/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (9,7,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨379, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,3,8) true (1409/2500) (39719/125000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨378, true, (39719/125000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.terms) hs (by decide +kernel) hr
    have hU := hb (⟨479, false, (70863/200000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,9)) ≤ (((70863/200000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (4,8,9)) :=
      Bracket.read_sound (b := (4,8,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (4,8,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor18
    norm_num [CoordinateRelation18.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨89, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (39719/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((39719/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((61789/500000),(183631/500000)), ((30979/250000),(482377/1000000)), ((632541/1000000),(219021/250000)), ((560223/1000000),(218521/250000)), ((632541/1000000),(219021/250000)), ((304731/500000),(218521/250000)), ((9391/20000),(100449/125000)), ((108289/500000),(263659/500000)), ((153309/500000),(92861/200000)), ((535399/1000000),(693633/1000000)), ((842089/1000000),1), ((6179/50000),(490493/1000000)), ((30979/250000),(382359/1000000)), ((418279/500000),1)]

def box0 : Box := [((31/251),(541/1250)), ((31/251),(486369/1000000)), ((107207/200000),(220/251)), ((107207/200000),(220/251)), ((539887/1000000),(220/251)), ((606173/1000000),(220/251)), ((444049/1000000),(814687/1000000)), ((43301/200000),(110189/200000)), ((43301/200000),(544511/1000000)), ((446747/1000000),(774121/1000000)), ((163501/200000),1), ((31/251),(245893/500000)), ((31/251),(19221/50000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(112469/250000)⟩, ⟨0,5,true,(137531/250000)⟩, ⟨1,0,false,(541/1250)⟩, ⟨2,1,false,(486369/1000000)⟩, ⟨3,12,false,(19221/50000)⟩, ⟨4,5,true,(606173/1000000)⟩, ⟨5,4,true,(539887/1000000)⟩, ⟨6,11,false,(245893/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(541/1250)), ((31/251),(486369/1000000)), ((107207/200000),(220/251)), ((538471/1000000),(220/251)), ((539887/1000000),(220/251)), ((606173/1000000),(220/251)), ((22721/50000),(404013/500000)), ((43301/200000),(136499/250000)), ((270639/1000000),(544511/1000000)), ((454837/1000000),(34951/50000)), ((163501/200000),1), ((31/251),(245893/500000)), ((31/251),(19221/50000)), ((26047/31250),1)]
def cutGroup1 : List Cut := [⟨7,13,true,(26047/31250)⟩, ⟨8,3,true,(538471/1000000)⟩, ⟨9,6,false,(404013/500000)⟩, ⟨10,7,false,(136499/250000)⟩, ⟨11,9,true,(454837/1000000)⟩, ⟨12,8,true,(270639/1000000)⟩, ⟨13,6,true,(22721/50000)⟩, ⟨14,9,false,(34951/50000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(83993/200000)), ((31/251),(96519/200000)), ((539887/1000000),(220/251)), ((538471/1000000),(220/251)), ((539887/1000000),(220/251)), ((121629/200000),(220/251)), ((91671/200000),(404013/500000)), ((43301/200000),(542543/1000000)), ((270639/1000000),(54283/100000)), ((454837/1000000),(34951/50000)), ((163501/200000),1), ((31/251),(245893/500000)), ((31/251),(9581/25000)), ((26047/31250),1)]
def cutGroup2 : List Cut := [⟨15,2,true,(539887/1000000)⟩, ⟨16,6,true,(91671/200000)⟩, ⟨17,7,false,(542543/1000000)⟩, ⟨18,8,false,(54283/100000)⟩, ⟨19,0,false,(83993/200000)⟩, ⟨20,1,false,(96519/200000)⟩, ⟨3,12,false,(9581/25000)⟩, ⟨4,5,true,(121629/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(411069/1000000)), ((31/251),(96519/200000)), ((539887/1000000),(220/251)), ((269951/500000),(220/251)), ((573771/1000000),(220/251)), ((121629/200000),(437601/500000)), ((91671/200000),(403421/500000)), ((43301/200000),(542543/1000000)), ((270639/1000000),(46941/100000)), ((454837/1000000),(34951/50000)), ((163501/200000),1), ((31/251),(245893/500000)), ((31/251),(9581/25000)), ((835289/1000000),1)]
def cutGroup3 : List Cut := [⟨5,4,true,(540419/1000000)⟩, ⟨7,5,false,(437601/500000)⟩, ⟨7,13,true,(835289/1000000)⟩, ⟨8,3,true,(269951/500000)⟩, ⟨9,6,false,(403421/500000)⟩, ⟨21,0,false,(411069/1000000)⟩, ⟨21,4,true,(573771/1000000)⟩, ⟨21,8,false,(46941/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(411069/1000000)), ((31/251),(96519/200000)), ((573771/1000000),(21907/25000)), ((269951/500000),(437601/500000)), ((573771/1000000),(21907/25000)), ((121629/200000),(437601/500000)), ((91671/200000),(403421/500000)), ((43301/200000),(542543/1000000)), ((152821/500000),(46941/100000)), ((500249/1000000),(86761/125000)), ((163501/200000),1), ((31/251),(245893/500000)), ((3093/25000),(9581/25000)), ((835289/1000000),1)]
def cutGroup4 : List Cut := [⟨21,9,true,(500249/1000000)⟩, ⟨12,8,true,(152821/500000)⟩, ⟨14,9,false,(86761/125000)⟩, ⟨22,3,false,(437601/500000)⟩, ⟨15,2,true,(573771/1000000)⟩, ⟨23,2,false,(21907/25000)⟩, ⟨24,4,false,(21907/25000)⟩, ⟨25,12,true,(3093/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61789/500000),(411069/1000000)), ((30933/250000),(482377/1000000)), ((573771/1000000),(21907/25000)), ((269951/500000),(437601/500000)), ((573771/1000000),(21907/25000)), ((121629/200000),(437601/500000)), ((461499/1000000),(403421/500000)), ((43301/200000),(270947/500000)), ((152821/500000),(46941/100000)), ((500249/1000000),(86761/125000)), ((163501/200000),1), ((6179/50000),(245893/500000)), ((30933/250000),(9581/25000)), ((835289/1000000),1)]
def cutGroup5 : List Cut := [⟨26,1,true,(3093/25000)⟩, ⟨16,6,true,(461499/1000000)⟩, ⟨17,7,false,(270947/500000)⟩, ⟨27,0,true,(61789/500000)⟩, ⟨28,1,true,(30933/250000)⟩, ⟨29,12,true,(30933/250000)⟩, ⟨30,11,true,(6179/50000)⟩, ⟨20,1,false,(482377/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61789/500000),(411069/1000000)), ((30933/250000),(482377/1000000)), ((573771/1000000),(219067/250000)), ((559393/1000000),(437601/500000)), ((573771/1000000),(21907/25000)), ((304731/500000),(218521/250000)), ((461499/1000000),(403421/500000)), ((43301/200000),(270947/500000)), ((152821/500000),(46941/100000)), ((500249/1000000),(86761/125000)), ((204433/250000),1), ((6179/50000),(490493/1000000)), ((30933/250000),(382359/1000000)), ((418279/500000),1)]
def cutGroup6 : List Cut := [⟨20,10,true,(204433/250000)⟩, ⟨3,12,false,(382359/1000000)⟩, ⟨4,5,true,(304731/500000)⟩, ⟨31,2,false,(219067/250000)⟩, ⟨32,3,true,(559393/1000000)⟩, ⟨6,11,false,(490493/1000000)⟩, ⟨7,5,false,(218521/250000)⟩, ⟨7,13,true,(418279/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((61789/500000),(183631/500000)), ((30933/250000),(482377/1000000)), ((573771/1000000),(219067/250000)), ((560223/1000000),(437601/500000)), ((632541/1000000),(21907/25000)), ((304731/500000),(218521/250000)), ((461499/1000000),(403281/500000)), ((43301/200000),(263659/500000)), ((152821/500000),(92861/200000)), ((535399/1000000),(86761/125000)), ((842089/1000000),1), ((6179/50000),(490493/1000000)), ((30933/250000),(382359/1000000)), ((418279/500000),1)]
def cutGroup7 : List Cut := [⟨8,3,true,(560223/1000000)⟩, ⟨9,6,false,(403281/500000)⟩, ⟨33,10,true,(842089/1000000)⟩, ⟨34,7,false,(263659/500000)⟩, ⟨21,0,false,(183631/500000)⟩, ⟨21,4,true,(632541/1000000)⟩, ⟨21,8,false,(92861/200000)⟩, ⟨21,9,true,(535399/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((61789/500000),(183631/500000)), ((30933/250000),(482377/1000000)), ((632541/1000000),(219021/250000)), ((560223/1000000),(218521/250000)), ((632541/1000000),(219067/250000)), ((304731/500000),(218521/250000)), ((461499/1000000),(100449/125000)), ((108289/500000),(263659/500000)), ((153309/500000),(92861/200000)), ((535399/1000000),(693633/1000000)), ((842089/1000000),1), ((6179/50000),(490493/1000000)), ((30933/250000),(382359/1000000)), ((418279/500000),1)]
def cutGroup8 : List Cut := [⟨35,7,true,(108289/500000)⟩, ⟨36,6,false,(100449/125000)⟩, ⟨12,8,true,(153309/500000)⟩, ⟨14,9,false,(693633/1000000)⟩, ⟨22,3,false,(218521/250000)⟩, ⟨15,2,true,(632541/1000000)⟩, ⟨15,4,false,(219067/250000)⟩, ⟨23,2,false,(219021/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨24,4,false,(219021/250000)⟩, ⟨25,12,true,(30979/250000)⟩, ⟨26,1,true,(30979/250000)⟩, ⟨16,6,true,(9391/20000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state105, e.Holds (areaVars W)) :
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
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hkept95 := retain_endpoints hstate94 retainChecked95
  have hstate95 := replayWithCorners_sound hs hx hr hkept95 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hkept104 := retain_endpoints hstate103 retainChecked104
  have hstate104 := replayWithCorners_sound hs hx hr hkept104 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  exact coordinate_bounds p hbox hs hstate105


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-10109007661/250000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-218962686033/1000000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((6718298871/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19894885587/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-42184774369/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-4288147971/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((544573469/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-46630185219/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-104636033667/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-2208674601/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1522052991/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-42059/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,7) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-14919576357/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-6230582277/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,7,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((12715737421/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-18739501471/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb17 := (Bracket.fact (2,6,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (288159677819/500000000000)⟩, ⟨479, false, (96006099363/250000000000)⟩, ⟨149, false, (409364974801/1000000000000)⟩, ⟨139, false, (11503547481/20000000000)⟩, ⟨129, false, (105354957421/250000000000)⟩, ⟨127, false, (2995943793/7812500000)⟩, ⟨249, false, (219021/250000)⟩, ⟨247, false, (102533704823/200000000000)⟩, ⟨124, false, (218521/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨349, true, (380259021803/1000000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (288159677819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((288159677819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,9) false (96006099363/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 false
              [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12])] ((96006099363/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (409364974801/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((409364974801/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (11503547481/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((11503547481/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (105354957421/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((105354957421/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (2995943793/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((2995943793/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (219021/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((219021/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (102533704823/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((102533704823/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218521/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218521/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (380259021803/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-380259021803/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 1 8 2 4 6 9
def clause : Clause := [[(-1,[246, 189]), (1,[469, 128]), (-1,[269, 148]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(-1,[126, 679]), (1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨7,2,4,1,6⟩
def clause : Clause := [[(-1,[247, 167]), (1,[127, 467]), (-1,[267, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(1,[127]), (-1,[279]), (-1,[129]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(-1,[247, 679]), (1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 25, 23], ⟨469, false, (126021/250000)⟩⟩, ⟨.polynomial 1, [19, 20, 16, 22, 18, 21, 4], ⟨467, true, (3801/31250)⟩⟩, ⟨.polynomial 2, [27, 13, 25, 19, 26, 17, 7], ⟨469, true, (258521/1000000)⟩⟩, ⟨.polynomial 2, [28, 14, 26, 20, 27, 18, 2], ⟨127, true, (196669/1000000)⟩⟩, ⟨.polynomial 3, [29, 14, 27, 20, 28, 18, 3], ⟨128, true, (83483/250000)⟩⟩, ⟨.polynomial 4, [14, 0, 27, 19, 28, 17, 5], ⟨267, true, (22783/200000)⟩⟩, ⟨.polynomial 5, [32, 15, 24, 28, 31, 17, 7], ⟨126, true, (51631/200000)⟩⟩, ⟨.polynomial 6, [15, 32, 0], ⟨146, false, (522929/1000000)⟩⟩]
def state0 : List Endpoint := [⟨146, false, (522929/1000000)⟩, ⟨126, true, (51631/200000)⟩, ⟨267, true, (22783/200000)⟩, ⟨128, true, (83483/250000)⟩, ⟨127, true, (196669/1000000)⟩, ⟨469, true, (258521/1000000)⟩, ⟨467, true, (3801/31250)⟩, ⟨469, false, (126021/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [33, 14, 5], ⟨269, false, (524563/1000000)⟩⟩, ⟨.polynomial 8, [3, 31, 18], ⟨269, true, (59983/200000)⟩⟩, ⟨.polynomial 9, [27, 8, 25], ⟨146, true, (19227/62500)⟩⟩, ⟨.polynomial 10, [24, 2], ⟨129, true, (135937/1000000)⟩⟩, ⟨.polynomial 11, [25, 4], ⟨149, true, (136383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [21, 2, 6, 38, 21], ⟨126, false, (118363/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,7, false⟩, [22, 3, 7, 39, 21, 10], ⟨267, false, (51353/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [23, 4, 8, 40, 21, 3], ⟨269, false, (460073/1000000)⟩⟩]
def state1 : List Endpoint := [⟨269, false, (460073/1000000)⟩, ⟨267, false, (51353/200000)⟩, ⟨126, false, (118363/250000)⟩, ⟨149, true, (136383/1000000)⟩, ⟨129, true, (135937/1000000)⟩, ⟨146, true, (19227/62500)⟩, ⟨269, true, (59983/200000)⟩, ⟨269, false, (524563/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [24, 5, 9, 41, 40, 3], ⟨469, true, (129381/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [23, 0, 7, 42, 25, 4], ⟨146, false, (467589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [24, 1, 8, 43, 24], ⟨469, false, (483169/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [25, 2, 9, 44, 23, 21], ⟨169, false, (186279/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [0, 29, 31, 35, 6, 24], ⟨127, false, (171139/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [1, 30, 32, 36, 14, 11], ⟨267, true, (34827/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [2, 31, 33, 37, 11, 5], ⟨467, true, (70693/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [3, 32, 34, 38, 25, 4], ⟨479, false, (68827/200000)⟩⟩]
def state2 : List Endpoint := [⟨479, false, (68827/200000)⟩, ⟨467, true, (70693/500000)⟩, ⟨267, true, (34827/250000)⟩, ⟨127, false, (171139/500000)⟩, ⟨169, false, (186279/500000)⟩, ⟨469, false, (483169/1000000)⟩, ⟨146, false, (467589/1000000)⟩, ⟨469, true, (129381/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 12, [2, 46, 33], ⟨269, true, (81327/250000)⟩⟩, ⟨.polynomial 13, [42, 2, 40], ⟨146, true, (163693/500000)⟩⟩, ⟨.polynomial 14, [51, 39, 1, 0, 7], ⟨126, true, (68531/250000)⟩⟩, ⟨.polynomial 14, [52, 40, 2, 1, 13], ⟨469, true, (1119/4000)⟩⟩, ⟨.polynomial 15, [1, 37, 3, 43, 8], ⟨267, true, (149633/1000000)⟩⟩, ⟨.polynomial 16, [3, 38, 1, 44, 9], ⟨467, true, (37889/250000)⟩⟩, ⟨.polynomial 17, [26, 39, 52, 45, 15], ⟨179, true, (104917/1000000)⟩⟩, ⟨.polynomial 2, [56, 0, 6, 48, 55, 46, 10], ⟨469, true, (152731/500000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (152731/500000)⟩, ⟨179, true, (104917/1000000)⟩, ⟨467, true, (37889/250000)⟩, ⟨267, true, (149633/1000000)⟩, ⟨469, true, (1119/4000)⟩, ⟨126, true, (68531/250000)⟩, ⟨146, true, (163693/500000)⟩, ⟨269, true, (81327/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (152731/500000)⟩, ⟨179, true, (104917/1000000)⟩, ⟨467, true, (37889/250000)⟩, ⟨267, true, (149633/1000000)⟩, ⟨146, true, (163693/500000)⟩, ⟨479, false, (68827/200000)⟩, ⟨146, false, (467589/1000000)⟩, ⟨269, false, (460073/1000000)⟩, ⟨149, false, (409364974801/1000000000000)⟩, ⟨129, false, (105354957421/250000000000)⟩, ⟨249, false, (219021/250000)⟩, ⟨124, false, (218521/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 6, 8, 14, 16, 34, 36, 38, 40, 41, 47, 49, 54, 57, 58] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 5, [17, 12, 4, 15, 16, 1, 5], ⟨126, true, (487/1600)⟩⟩, ⟨.polynomial 8, [4, 16, 13], ⟨269, true, (335633/1000000)⟩⟩, ⟨.polynomial 9, [16, 4, 15], ⟨146, true, (84389/250000)⟩⟩, ⟨.polynomial 18, [16, 4, 15], ⟨169, true, (290917/1000000)⟩⟩, ⟨.polynomial 10, [0, 11], ⟨129, true, (160083/1000000)⟩⟩, ⟨.polynomial 11, [1, 11], ⟨149, true, (31589/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [17, 3, 5, 22, 17], ⟨126, false, (55441/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [18, 4, 6, 23, 17, 2], ⟨269, false, (427511/1000000)⟩⟩]
def state4 : List Endpoint := [⟨269, false, (427511/1000000)⟩, ⟨126, false, (55441/125000)⟩, ⟨149, true, (31589/200000)⟩, ⟨129, true, (160083/1000000)⟩, ⟨169, true, (290917/1000000)⟩, ⟨146, true, (84389/250000)⟩, ⟨269, true, (335633/1000000)⟩, ⟨126, true, (487/1600)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [18, 8, 6, 24, 19, 2], ⟨146, false, (429663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [19, 9, 7, 25, 19], ⟨469, false, (447451/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [20, 10, 8, 26, 19, 18], ⟨169, false, (372067/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [3, 23, 26, 14, 27, 1], ⟨467, false, (46509/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [3, 25, 14, 26, 28, 5], ⟨267, false, (231397/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,1, false⟩, [2, 25, 14, 26, 6, 22], ⟨127, false, (16357/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [3, 26, 15, 27, 13, 12], ⟨267, true, (159973/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [4, 27, 16, 28, 12, 15], ⟨467, true, (6429/40000)⟩⟩]
def state5 : List Endpoint := [⟨467, true, (6429/40000)⟩, ⟨267, true, (159973/1000000)⟩, ⟨127, false, (16357/50000)⟩, ⟨267, false, (231397/1000000)⟩, ⟨467, false, (46509/200000)⟩, ⟨169, false, (372067/1000000)⟩, ⟨469, false, (447451/1000000)⟩, ⟨146, false, (429663/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [5, 28, 17, 29, 24, 6], ⟨479, false, (326089/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 1,9, false⟩, [6, 29, 18, 30, 6], ⟨179, false, (186067/1000000)⟩⟩, ⟨.polynomial 19, [34, 17, 15], ⟨124, true, (734931/1000000)⟩⟩, ⟨.polynomial 20, [35, 4, 3], ⟨247, true, (206849/500000)⟩⟩, ⟨.polynomial 0, [36, 18, 20], ⟨249, true, (146819/200000)⟩⟩, ⟨.polynomial 12, [6, 36, 33], ⟨269, true, (345973/1000000)⟩⟩, ⟨.polynomial 13, [36, 6, 35], ⟨146, true, (13869/40000)⟩⟩, ⟨.polynomial 14, [39, 19, 1, 0, 13], ⟨126, true, (82139/250000)⟩⟩]
def state6 : List Endpoint := [⟨126, true, (82139/250000)⟩, ⟨146, true, (13869/40000)⟩, ⟨269, true, (345973/1000000)⟩, ⟨249, true, (146819/200000)⟩, ⟨247, true, (206849/500000)⟩, ⟨124, true, (734931/1000000)⟩, ⟨179, false, (186067/1000000)⟩, ⟨479, false, (326089/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [40, 20, 2, 1, 17], ⟨469, true, (165731/500000)⟩⟩, ⟨.polynomial 15, [1, 37, 3, 38, 14], ⟨267, true, (168601/1000000)⟩⟩, ⟨.polynomial 16, [3, 38, 1, 39, 15], ⟨467, true, (42379/250000)⟩⟩, ⟨.polynomial 21, [7, 40, 1, 41, 15], ⟨127, true, (116437/500000)⟩⟩, ⟨.polynomial 17, [0, 40, 43, 41, 15], ⟨179, true, (13097/100000)⟩⟩, ⟨.polynomial 2, [45, 0, 7, 43, 8, 42, 15], ⟨469, true, (86069/250000)⟩⟩, ⟨.polynomial 5, [11, 42, 7, 45, 46, 1, 13], ⟨126, true, (172919/500000)⟩⟩, ⟨.polynomial 5, [12, 43, 8, 46, 47, 2, 24], ⟨479, true, (127133/500000)⟩⟩]
def state7 : List Endpoint := [⟨479, true, (127133/500000)⟩, ⟨126, true, (172919/500000)⟩, ⟨469, true, (86069/250000)⟩, ⟨179, true, (13097/100000)⟩, ⟨127, true, (116437/500000)⟩, ⟨467, true, (42379/250000)⟩, ⟨267, true, (168601/1000000)⟩, ⟨469, true, (165731/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [1, 24, 28], ⟨129, true, (52311/250000)⟩⟩, ⟨.polynomial 23, [19, 48, 15], ⟨129, false, (420207/1000000)⟩⟩, ⟨.polynomial 8, [8, 49, 46], ⟨269, true, (354601/1000000)⟩⟩, ⟨.polynomial 9, [49, 8, 48], ⟨146, true, (88879/250000)⟩⟩, ⟨.polynomial 9, [27, 9, 49], ⟨147, false, (167147/1000000)⟩⟩, ⟨.polynomial 24, [0, 5, 8], ⟨149, true, (218089/1000000)⟩⟩, ⟨.polynomial 18, [51, 9, 50], ⟨169, true, (31697/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [50, 3, 8, 55, 50], ⟨126, false, (13299/31250)⟩⟩]
def state8 : List Endpoint := [⟨126, false, (13299/31250)⟩, ⟨169, true, (31697/100000)⟩, ⟨149, true, (218089/1000000)⟩, ⟨147, false, (167147/1000000)⟩, ⟨146, true, (88879/250000)⟩, ⟨269, true, (354601/1000000)⟩, ⟨129, false, (420207/1000000)⟩, ⟨129, true, (52311/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨126, false, (13299/31250)⟩, ⟨169, true, (31697/100000)⟩, ⟨149, true, (218089/1000000)⟩, ⟨146, true, (88879/250000)⟩, ⟨269, true, (354601/1000000)⟩, ⟨129, false, (420207/1000000)⟩, ⟨129, true, (52311/250000)⟩, ⟨126, true, (172919/500000)⟩, ⟨469, true, (86069/250000)⟩, ⟨179, true, (13097/100000)⟩, ⟨467, true, (42379/250000)⟩, ⟨267, true, (168601/1000000)⟩, ⟨149, false, (409364974801/1000000000000)⟩, ⟨249, false, (219021/250000)⟩, ⟨124, false, (218521/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 9, 10, 11, 13, 14, 48, 50, 51, 52, 53, 54, 55, 56] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [14, 3, 7, 19, 13, 6], ⟨269, false, (404279/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [15, 4, 8, 20, 6, 13], ⟨169, false, (371209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [15, 10, 6, 21, 16, 4], ⟨146, false, (202177/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [16, 11, 7, 22, 16], ⟨469, false, (428483/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [3, 19, 22, 15, 23, 0], ⟨467, false, (104977/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [2, 21, 15, 22, 24, 5], ⟨267, false, (208421/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [4, 21, 15, 22, 13, 10], ⟨267, true, (87741/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,6, true⟩, [5, 22, 16, 23, 10, 15], ⟨467, true, (4383/25000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (4383/25000)⟩, ⟨267, true, (87741/500000)⟩, ⟨267, false, (208421/1000000)⟩, ⟨467, false, (104977/500000)⟩, ⟨469, false, (428483/1000000)⟩, ⟨146, false, (202177/500000)⟩, ⟨169, false, (371209/1000000)⟩, ⟨269, false, (404279/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,9, true⟩, [6, 23, 17, 24, 20, 4], ⟨479, false, (63269/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 1,9, false⟩, [7, 24, 18, 25, 7], ⟨179, false, (185209/1000000)⟩⟩, ⟨.polynomial 19, [29, 17, 13], ⟨124, true, (397177/500000)⟩⟩, ⟨.polynomial 20, [30, 4, 3], ⟨247, true, (221901/500000)⟩⟩, ⟨.polynomial 12, [5, 30, 27], ⟨269, true, (180741/500000)⟩⟩, ⟨.polynomial 13, [30, 5, 29], ⟨146, true, (9033/25000)⟩⟩, ⟨.polynomial 14, [33, 15, 1, 0, 10], ⟨126, true, (373617/1000000)⟩⟩, ⟨.polynomial 14, [34, 16, 2, 1, 15], ⟨469, true, (23511/62500)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (23511/62500)⟩, ⟨126, true, (373617/1000000)⟩, ⟨146, true, (9033/25000)⟩, ⟨269, true, (180741/500000)⟩, ⟨247, true, (221901/500000)⟩, ⟨124, true, (397177/500000)⟩, ⟨179, false, (185209/1000000)⟩, ⟨479, false, (63269/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [1, 31, 3, 32, 14], ⟨267, true, (92083/500000)⟩⟩, ⟨.polynomial 16, [3, 32, 1, 33, 15], ⟨467, true, (92383/500000)⟩⟩, ⟨.polynomial 21, [6, 34, 1, 35, 13], ⟨127, true, (278161/1000000)⟩⟩, ⟨.polynomial 25, [7, 34, 37, 1, 13], ⟨479, true, (140237/500000)⟩⟩, ⟨.polynomial 17, [1, 35, 38, 36, 10], ⟨267, true, (186373/1000000)⟩⟩, ⟨.polynomial 17, [2, 36, 39, 37, 15], ⟨179, true, (10351/62500)⟩⟩, ⟨.polynomial 26, [39, 37, 2, 38, 12], ⟨467, true, (93767/500000)⟩⟩, ⟨.polynomial 5, [12, 38, 9, 41, 42, 1, 14], ⟨126, true, (97109/250000)⟩⟩]
def state11 : List Endpoint := [⟨126, true, (97109/250000)⟩, ⟨467, true, (93767/500000)⟩, ⟨179, true, (10351/62500)⟩, ⟨267, true, (186373/1000000)⟩, ⟨479, true, (140237/500000)⟩, ⟨127, true, (278161/1000000)⟩, ⟨467, true, (92383/500000)⟩, ⟨267, true, (92083/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨126, true, (97109/250000)⟩, ⟨467, true, (93767/500000)⟩, ⟨179, true, (10351/62500)⟩, ⟨267, true, (186373/1000000)⟩, ⟨249, false, (219021/250000)⟩, ⟨124, false, (218521/250000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 37, 38, 39, 40, 41, 42, 43] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 27, [10, 3, 1], ⟨247, true, (466907/1000000)⟩⟩, ⟨.polynomial 28, [0, 5, 10], ⟨479, false, (316177/1000000)⟩⟩, ⟨.polynomial 9, [10, 3, 9], ⟨146, true, (186767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 7,9, false⟩, [8, 0, 3, 13, 12, 1, 5], ⟨679, false, (90057/1000000)⟩⟩]
def state12 : List Endpoint := [⟨679, false, (90057/1000000)⟩, ⟨146, true, (186767/500000)⟩, ⟨479, false, (316177/1000000)⟩, ⟨247, true, (466907/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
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
  exact false_of_endpoints (index := areaIndex (6,7,9))
    (l := 10) (u := 0) (low := (93/1000)) (high := (90057/1000000))
    hstate12 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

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
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmpmmppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppmp
