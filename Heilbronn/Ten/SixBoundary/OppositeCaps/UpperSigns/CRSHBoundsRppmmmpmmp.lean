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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpmm

/-! The scalar contradiction of the CR/SH route BoundsRppmmmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmmp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((387037120573/6275000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((57963813331/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3087506128079/110440000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((40846588171/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((26864563/1575025000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-2836150490459/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((19615854094409/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-996718812259/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((43209/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((880796698627/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-222472842751/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨156, false, (5530304249/7875125000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (232507/500000)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6561515159/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19949909767299/62750000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (267493/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267493/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,6) true (5530304249/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((5530304249/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((232507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((232507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (232507/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((232507/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (26009136967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((26009136967/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (123333105643/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((123333105643/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6561515159/7875125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6561515159/7875125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (19949909767299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-19949909767299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 4 5 1 false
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
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 0 5 2 1 7 8
def clause : Clause := [[(1,[127, 58]), (-1,[178, 25]), (-1,[278, 15]), (-1,[128, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 67, 59], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [77, 67, 75, 72, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [74, 61, 73, 69, 16], ⟨37, true, (180161/1000000)⟩⟩, ⟨.polynomial 3, [70, 61, 68, 62, 17], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [70, 37, 69, 38, 20], ⟨589, true, (11151/100000)⟩⟩, ⟨.polynomial 5, [54, 32, 49, 38, 8], ⟨359, true, (65847/500000)⟩⟩, ⟨.polynomial 6, [61, 29, 58, 37, 8], ⟨127, true, (100533/1000000)⟩⟩, ⟨.polynomial 7, [55, 30, 50, 38, 9], ⟨137, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (120173/1000000)⟩, ⟨127, true, (100533/1000000)⟩, ⟨359, true, (65847/500000)⟩, ⟨589, true, (11151/100000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180161/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 58, 67, 61, 7], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 9, [75, 34, 69, 37, 22], ⟨568, true, (6249/50000)⟩⟩, ⟨.polynomial 10, [72, 5, 68, 37, 10], ⟨59, true, (13571/125000)⟩⟩, ⟨.polynomial 11, [50, 0, 48, 78, 49, 77, 30], ⟨789, true, (68899/500000)⟩⟩, ⟨.polynomial 12, [37, 87, 72, 67, 75, 66, 22], ⟨16, true, (2176/15625)⟩⟩, ⟨.polynomial 13, [80, 50, 72, 7, 79, 51, 30], ⟨578, true, (151587/1000000)⟩⟩, ⟨.polynomial 14, [88, 44, 80, 68, 12, 49, 22], ⟨46, true, (60611/500000)⟩⟩, ⟨.polynomial 15, [81, 36, 10, 76, 4, 37, 27], ⟨567, true, (96987/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (96987/1000000)⟩, ⟨46, true, (60611/500000)⟩, ⟨578, true, (151587/1000000)⟩, ⟨16, true, (2176/15625)⟩, ⟨789, true, (68899/500000)⟩, ⟨59, true, (13571/125000)⟩, ⟨568, true, (6249/50000)⟩, ⟨27, true, (102863/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 83, 69], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 17, [36, 14, 84], ⟨357, false, (301667/500000)⟩⟩, ⟨.polynomial 18, [32, 78, 8], ⟨56, false, (131703/200000)⟩⟩, ⟨.polynomial 19, [86, 33, 5], ⟨78, false, (157977/250000)⟩⟩, ⟨.polynomial 20, [7, 80, 45], ⟨18, true, (20329/62500)⟩⟩, ⟨.polynomial 21, [50, 7, 44], ⟨158, true, (337587/1000000)⟩⟩, ⟨.polynomial 22, [61, 2], ⟨38, true, (106661/1000000)⟩⟩, ⟨.polynomial 23, [62, 5], ⟨358, true, (57227/500000)⟩⟩]
def state2 : List Endpoint := [⟨358, true, (57227/500000)⟩, ⟨38, true, (106661/1000000)⟩, ⟨158, true, (337587/1000000)⟩, ⟨18, true, (20329/62500)⟩, ⟨78, false, (157977/250000)⟩, ⟨56, false, (131703/200000)⟩, ⟨357, false, (301667/500000)⟩, ⟨25, true, (288863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 25, [73], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [43, 64, 22, 23, 92, 2, 21], ⟨578, true, (176413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [42, 57, 87, 12, 103, 84, 83], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 12, 89, 95, 90, 55, 52], ⟨179, true, (29817/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [43, 2, 88, 96, 12, 27], ⟨27, true, (102903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [44, 3, 89, 97, 44], ⟨78, false, (303541/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [45, 4, 90, 98, 20, 89], ⟨79, true, (21639/200000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (21639/200000)⟩, ⟨78, false, (303541/500000)⟩, ⟨27, true, (102903/1000000)⟩, ⟨179, true, (29817/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (176413/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [46, 5, 91, 99, 52, 39, 77], ⟨347, false, (24709/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [47, 6, 92, 100, 52, 9], ⟨357, false, (9847/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [48, 7, 93, 101, 52, 38], ⟨378, false, (215987/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [48, 60, 95, 22, 97, 47], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 61, 96, 23, 106, 72, 70], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [50, 62, 97, 24, 103, 15], ⟨568, true, (127409/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 59, 6, 99, 108, 1, 71], ⟨457, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 60, 7, 100, 105, 1, 34], ⟨578, true, (3089/15625)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (3089/15625)⟩, ⟨457, true, (24827/200000)⟩, ⟨568, true, (127409/1000000)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (215987/500000)⟩, ⟨357, false, (9847/20000)⟩, ⟨347, false, (24709/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (3089/15625)⟩, ⟨457, true, (24827/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (215987/500000)⟩, ⟨357, false, (9847/20000)⟩, ⟨347, false, (24709/40000)⟩, ⟨78, false, (303541/500000)⟩, ⟨27, true, (102903/1000000)⟩, ⟨179, true, (29817/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (106661/1000000)⟩, ⟨18, true, (20329/62500)⟩, ⟨25, true, (288863/1000000)⟩, ⟨789, true, (68899/500000)⟩, ⟨59, true, (13571/125000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (100533/1000000)⟩, ⟨359, true, (65847/500000)⟩, ⟨578, false, (100899/200000)⟩, ⟨156, false, (5530304249/7875125000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6561515159/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (267493/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (267493/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 19, 23, 28, 29, 32, 33, 34, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 112, 113, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 39, 68, 69, 76, 1, 49], ⟨456, true, (126263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 40, 69, 70, 67, 16], ⟨689, true, (1991/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [31, 47, 63, 65, 16, 78, 74], ⟨56, true, (84717/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [32, 48, 64, 66, 81, 78, 16], ⟨16, true, (75969/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [33, 49, 65, 67, 11, 78, 71], ⟨67, true, (30151/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [34, 50, 66, 68, 67, 6, 5], ⟨567, true, (5607/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 50, 24, 68, 69, 5, 53], ⟨467, true, (5899/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 53, 24, 64, 87, 86, 85], ⟨27, true, (2083/20000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (2083/20000)⟩, ⟨467, true, (5899/50000)⟩, ⟨567, true, (5607/50000)⟩, ⟨67, true, (30151/250000)⟩, ⟨16, true, (75969/500000)⟩, ⟨56, true, (84717/250000)⟩, ⟨689, true, (1991/15625)⟩, ⟨456, true, (126263/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 54, 25, 65, 19, 72], ⟨127, true, (102953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 55, 26, 66, 28, 57, 52], ⟨579, true, (19421/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [15, 3, 64, 68, 90, 89, 2], ⟨26, true, (53461/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [16, 4, 65, 69, 22, 75, 2], ⟨126, true, (10081/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 5, 66, 70, 71, 29], ⟨136, true, (4903/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 52, 66, 67, 36, 33], ⟨568, false, (387383/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [35, 56, 8, 58, 28, 92, 3], ⟨27, true, (60391/500000)⟩⟩, ⟨.polynomial 26, [0, 88, 77], ⟨25, true, (153391/500000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (153391/500000)⟩, ⟨27, true, (60391/500000)⟩, ⟨568, false, (387383/1000000)⟩, ⟨136, true, (4903/40000)⟩, ⟨126, true, (10081/50000)⟩, ⟨26, true, (53461/500000)⟩, ⟨579, true, (19421/200000)⟩, ⟨127, true, (102953/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 27, [90, 89, 17], ⟨45, true, (62027/200000)⟩⟩, ⟨.polynomial 0, [49, 90, 17], ⟨78, false, (585799/1000000)⟩⟩, ⟨.polynomial 28, [14, 86, 59], ⟨18, true, (168969/500000)⟩⟩, ⟨.polynomial 29, [14, 87, 58], ⟨78, true, (76651/250000)⟩⟩, ⟨.polynomial 30, [29, 83, 78], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 31, [9, 82, 62], ⟨128, true, (19381/50000)⟩⟩, ⟨.polynomial 32, [80, 76, 15], ⟨347, true, (15199/50000)⟩⟩, ⟨.polynomial 33, [10, 76, 64], ⟨138, true, (12343/40000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (12343/40000)⟩, ⟨347, true, (15199/50000)⟩, ⟨128, true, (19381/50000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (168969/500000)⟩, ⟨78, false, (585799/1000000)⟩, ⟨45, true, (62027/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [77, 76, 22], ⟨389, true, (19589/62500)⟩⟩, ⟨.polynomial 35, [71, 18, 67], ⟨146, true, (15199/50000)⟩⟩, ⟨.polynomial 36, [70, 20, 68], ⟨156, true, (14907/50000)⟩⟩, ⟨.polynomial 37, [71, 27, 67], ⟨158, true, (23981/62500)⟩⟩, ⟨.polynomial 38, [70, 36, 66], ⟨169, true, (76317/250000)⟩⟩, ⟨.polynomial 39, [69, 37, 44], ⟨189, true, (175033/500000)⟩⟩, ⟨.polynomial 1, [110, 102, 14, 42, 66], ⟨28, true, (110969/1000000)⟩⟩, ⟨.polynomial 2, [108, 11, 43, 104, 63], ⟨37, true, (198459/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (198459/1000000)⟩, ⟨28, true, (110969/1000000)⟩, ⟨189, true, (175033/500000)⟩, ⟨169, true, (76317/250000)⟩, ⟨158, true, (23981/62500)⟩, ⟨156, true, (14907/50000)⟩, ⟨146, true, (15199/50000)⟩, ⟨389, true, (19589/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [104, 102, 48, 13, 63], ⟨15, true, (23099/200000)⟩⟩, ⟨.polynomial 3, [106, 99, 49, 13, 65], ⟨79, true, (55807/500000)⟩⟩, ⟨.polynomial 41, [17, 77, 1, 82, 44], ⟨59, true, (64679/500000)⟩⟩, ⟨.polynomial 5, [95, 78, 90, 83, 45], ⟨359, true, (200129/1000000)⟩⟩, ⟨.polynomial 42, [85, 79, 84, 8, 46], ⟨589, true, (72439/500000)⟩⟩, ⟨.polynomial 43, [115, 96, 112, 48, 67], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 6, [102, 78, 16, 84, 60], ⟨127, true, (113949/1000000)⟩⟩, ⟨.polynomial 44, [36, 80, 107, 12, 25], ⟨16, true, (4779/31250)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (4779/31250)⟩, ⟨127, true, (113949/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (72439/500000)⟩, ⟨359, true, (200129/1000000)⟩, ⟨59, true, (64679/500000)⟩, ⟨79, true, (55807/500000)⟩, ⟨15, true, (23099/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (4779/31250)⟩, ⟨127, true, (113949/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (72439/500000)⟩, ⟨359, true, (200129/1000000)⟩, ⟨59, true, (64679/500000)⟩, ⟨79, true, (55807/500000)⟩, ⟨15, true, (23099/200000)⟩, ⟨37, true, (198459/1000000)⟩, ⟨28, true, (110969/1000000)⟩, ⟨189, true, (175033/500000)⟩, ⟨169, true, (76317/250000)⟩, ⟨146, true, (15199/50000)⟩, ⟨389, true, (19589/62500)⟩, ⟨138, true, (12343/40000)⟩, ⟨347, true, (15199/50000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (168969/500000)⟩, ⟨78, false, (585799/1000000)⟩, ⟨45, true, (62027/200000)⟩, ⟨25, true, (153391/500000)⟩, ⟨27, true, (60391/500000)⟩, ⟨579, true, (19421/200000)⟩, ⟨467, true, (5899/50000)⟩, ⟨567, true, (5607/50000)⟩, ⟨67, true, (30151/250000)⟩, ⟨456, true, (126263/1000000)⟩, ⟨578, true, (3089/15625)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (9847/20000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6561515159/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (267493/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 33, 34, 35, 39, 40, 42, 44, 50, 51, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 117, 118, 120] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 45, [74, 48, 71, 28, 19], ⟨568, true, (141563/1000000)⟩⟩, ⟨.polynomial 46, [50, 78, 59, 8, 15, 76, 42], ⟨137, true, (126269/1000000)⟩⟩, ⟨.polynomial 11, [60, 7, 15, 77, 59, 76, 47], ⟨789, true, (37017/250000)⟩⟩, ⟨.polynomial 14, [24, 56, 77, 70, 12, 30, 40], ⟨46, true, (32423/250000)⟩⟩, ⟨.polynomial 47, [22, 27, 14, 79, 76, 32, 44], ⟨157, true, (95559/1000000)⟩⟩, ⟨.polynomial 48, [21, 56, 73, 66, 37, 29, 40], ⟨267, true, (126359/1000000)⟩⟩, ⟨.polynomial 18, [47, 77, 5], ⟨56, false, (160483/250000)⟩⟩, ⟨.polynomial 19, [82, 48, 24], ⟨578, false, (476891/1000000)⟩⟩]
def state10 : List Endpoint := [⟨578, false, (476891/1000000)⟩, ⟨56, false, (160483/250000)⟩, ⟨267, true, (126359/1000000)⟩, ⟨157, true, (95559/1000000)⟩, ⟨46, true, (32423/250000)⟩, ⟨789, true, (37017/250000)⟩, ⟨137, true, (126269/1000000)⟩, ⟨568, true, (141563/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [8, 79, 58], ⟨18, true, (21183/62500)⟩⟩, ⟨.polynomial 49, [3, 74, 57], ⟨278, true, (312359/1000000)⟩⟩, ⟨.polynomial 22, [68, 29], ⟨38, true, (29809/250000)⟩⟩, ⟨.polynomial 23, [69, 41], ⟨358, true, (72361/500000)⟩⟩, ⟨.polynomial 50, [27, 48], ⟨357, true, (165803/1000000)⟩⟩, ⟨.polynomial 24, [29], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [57, 71, 20, 22, 88, 2, 17], ⟨578, true, (10281/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [57, 68, 86, 11, 94, 31, 84], ⟨236, true, (118809/1000000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (118809/1000000)⟩, ⟨578, true, (10281/50000)⟩, ⟨123, true, (75493/250000)⟩, ⟨357, true, (165803/1000000)⟩, ⟨358, true, (72361/500000)⟩, ⟨38, true, (29809/250000)⟩, ⟨278, true, (312359/1000000)⟩, ⟨18, true, (21183/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 41, 42, 91, 88, 68, 27], ⟨179, true, (15469/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [58, 2, 34, 92, 58], ⟨78, false, (4623/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [59, 3, 35, 93, 23, 88], ⟨79, true, (59443/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [60, 4, 36, 94, 65, 55, 81], ⟨347, false, (60613/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 5, 37, 95, 64, 53], ⟨378, false, (215541/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [50, 68, 2, 47, 41, 48, 76], ⟨457, true, (32559/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [51, 69, 3, 48, 96, 21, 25], ⟨578, true, (221403/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 71, 94, 49, 43, 1, 79], ⟨456, true, (133937/1000000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (133937/1000000)⟩, ⟨578, true, (221403/1000000)⟩, ⟨457, true, (32559/250000)⟩, ⟨378, false, (215541/500000)⟩, ⟨347, false, (60613/100000)⟩, ⟨79, true, (59443/500000)⟩, ⟨78, false, (4623/8000)⟩, ⟨179, true, (15469/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 72, 95, 50, 94, 21], ⟨689, true, (135517/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [64, 78, 90, 92, 46, 45, 99], ⟨56, true, (361817/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [65, 79, 91, 93, 48, 102, 43], ⟨67, true, (63507/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 80, 92, 94, 93, 5, 4], ⟨567, true, (5817/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 23, 29, 94, 95, 4, 40], ⟨467, true, (12239/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 83, 27, 44, 33, 84, 81], ⟨579, true, (52183/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 1, 91, 93, 16, 98, 31], ⟨126, true, (43303/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [11, 2, 92, 94, 95, 29], ⟨136, true, (25171/200000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (25171/200000)⟩, ⟨126, true, (43303/200000)⟩, ⟨579, true, (52183/500000)⟩, ⟨467, true, (12239/100000)⟩, ⟨567, true, (5817/50000)⟩, ⟨67, true, (63507/500000)⟩, ⟨56, true, (361817/1000000)⟩, ⟨689, true, (135517/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨136, true, (25171/200000)⟩, ⟨126, true, (43303/200000)⟩, ⟨579, true, (52183/500000)⟩, ⟨467, true, (12239/100000)⟩, ⟨567, true, (5817/50000)⟩, ⟨67, true, (63507/500000)⟩, ⟨56, true, (361817/1000000)⟩, ⟨689, true, (135517/1000000)⟩, ⟨456, true, (133937/1000000)⟩, ⟨578, true, (221403/1000000)⟩, ⟨457, true, (32559/250000)⟩, ⟨378, false, (215541/500000)⟩, ⟨179, true, (15469/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨357, true, (165803/1000000)⟩, ⟨38, true, (29809/250000)⟩, ⟨278, true, (312359/1000000)⟩, ⟨18, true, (21183/62500)⟩, ⟨578, false, (476891/1000000)⟩, ⟨157, true, (95559/1000000)⟩, ⟨789, true, (37017/250000)⟩, ⟨137, true, (126269/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨59, true, (64679/500000)⟩, ⟨25, true, (153391/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6561515159/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (267493/500000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 18, 19, 21, 22, 23, 24, 27, 29, 30, 34, 37, 53, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [28, 20, 22, 15, 72, 25, 71], ⟨27, true, (123797/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [12, 42, 54, 55, 24, 67, 19], ⟨16, true, (161037/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 43, 55, 56, 29, 21], ⟨568, false, (371447/1000000)⟩⟩, ⟨.polynomial 26, [2, 71, 62], ⟨25, true, (309797/1000000)⟩⟩, ⟨.polynomial 27, [73, 72, 14], ⟨45, true, (79059/250000)⟩⟩, ⟨.polynomial 0, [40, 73, 14], ⟨78, false, (140523/250000)⟩⟩, ⟨.polynomial 28, [4, 70, 49], ⟨18, true, (347037/1000000)⟩⟩, ⟨.polynomial 29, [12, 71, 48], ⟨78, true, (156507/500000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (156507/500000)⟩, ⟨18, true, (347037/1000000)⟩, ⟨78, false, (140523/250000)⟩, ⟨45, true, (79059/250000)⟩, ⟨25, true, (309797/1000000)⟩, ⟨568, false, (371447/1000000)⟩, ⟨16, true, (161037/1000000)⟩, ⟨27, true, (123797/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [21, 68, 64], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 31, [10, 67, 52], ⟨128, true, (80503/200000)⟩⟩, ⟨.polynomial 32, [66, 64, 13], ⟨347, true, (30839/100000)⟩⟩, ⟨.polynomial 33, [11, 64, 54], ⟨138, true, (62371/200000)⟩⟩, ⟨.polynomial 34, [65, 64, 19], ⟨389, true, (321517/1000000)⟩⟩, ⟨.polynomial 35, [60, 16, 57], ⟨146, true, (30839/100000)⟩⟩, ⟨.polynomial 36, [34, 18, 58], ⟨156, true, (304899/1000000)⟩⟩, ⟨.polynomial 37, [35, 24, 57], ⟨158, true, (204981/500000)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (204981/500000)⟩, ⟨156, true, (304899/1000000)⟩, ⟨146, true, (30839/100000)⟩, ⟨389, true, (321517/1000000)⟩, ⟨138, true, (62371/200000)⟩, ⟨347, true, (30839/100000)⟩, ⟨128, true, (80503/200000)⟩, ⟨234, true, (304809/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [60, 28, 56], ⟨169, true, (38719/125000)⟩⟩, ⟨.polynomial 39, [59, 29, 38], ⟨189, true, (18241/50000)⟩⟩, ⟨.polynomial 1, [90, 85, 14, 34, 56], ⟨28, true, (5789/50000)⟩⟩, ⟨.polynomial 40, [86, 84, 43, 12, 53], ⟨15, true, (62427/500000)⟩⟩, ⟨.polynomial 41, [15, 65, 0, 68, 46], ⟨59, true, (16757/125000)⟩⟩, ⟨.polynomial 42, [70, 66, 69, 5, 47], ⟨589, true, (152861/1000000)⟩⟩, ⟨.polynomial 44, [28, 65, 86, 7, 19], ⟨16, true, (166927/1000000)⟩⟩, ⟨.polynomial 45, [90, 64, 87, 32, 17], ⟨568, true, (4733/31250)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (4733/31250)⟩, ⟨16, true, (166927/1000000)⟩, ⟨589, true, (152861/1000000)⟩, ⟨59, true, (16757/125000)⟩, ⟨15, true, (62427/500000)⟩, ⟨28, true, (5789/50000)⟩, ⟨189, true, (18241/50000)⟩, ⟨169, true, (38719/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 51, [88, 45, 87, 65, 18], ⟨689, true, (69661/500000)⟩⟩, ⟨.polynomial 52, [67, 21, 42, 5, 15, 93, 60], ⟨127, true, (60037/500000)⟩⟩, ⟨.polynomial 46, [68, 96, 77, 6, 14, 94, 61], ⟨137, true, (32399/250000)⟩⟩, ⟨.polynomial 11, [78, 6, 14, 95, 77, 94, 65], ⟨789, true, (75211/500000)⟩⟩, ⟨.polynomial 14, [24, 74, 95, 88, 9, 36, 59], ⟨46, true, (32961/250000)⟩⟩, ⟨.polynomial 47, [22, 31, 11, 97, 94, 38, 63], ⟨157, true, (103523/1000000)⟩⟩, ⟨.polynomial 48, [21, 74, 91, 84, 44, 33, 59], ⟨267, true, (16409/125000)⟩⟩, ⟨.polynomial 53, [27, 72, 90, 95, 99, 89, 28], ⟨27, true, (124133/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (124133/1000000)⟩, ⟨267, true, (16409/125000)⟩, ⟨157, true, (103523/1000000)⟩, ⟨46, true, (32961/250000)⟩, ⟨789, true, (75211/500000)⟩, ⟨137, true, (32399/250000)⟩, ⟨127, true, (60037/500000)⟩, ⟨689, true, (69661/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (124133/1000000)⟩, ⟨267, true, (16409/125000)⟩, ⟨157, true, (103523/1000000)⟩, ⟨46, true, (32961/250000)⟩, ⟨789, true, (75211/500000)⟩, ⟨137, true, (32399/250000)⟩, ⟨127, true, (60037/500000)⟩, ⟨689, true, (69661/500000)⟩, ⟨568, true, (4733/31250)⟩, ⟨16, true, (166927/1000000)⟩, ⟨589, true, (152861/1000000)⟩, ⟨59, true, (16757/125000)⟩, ⟨169, true, (38719/125000)⟩, ⟨146, true, (30839/100000)⟩, ⟨347, true, (30839/100000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (156507/500000)⟩, ⟨78, false, (140523/250000)⟩, ⟨45, true, (79059/250000)⟩, ⟨579, true, (52183/500000)⟩, ⟨567, true, (5817/50000)⟩, ⟨67, true, (63507/500000)⟩, ⟨456, true, (133937/1000000)⟩, ⟨578, true, (221403/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6561515159/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 18, 21, 23, 24, 26, 27, 34, 36, 37, 40, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [0, 65, 57], ⟨25, true, (310133/1000000)⟩⟩, ⟨.polynomial 18, [34, 63, 9], ⟨56, false, (632039/1000000)⟩⟩, ⟨.polynomial 19, [67, 35, 18], ⟨578, false, (470481/1000000)⟩⟩, ⟨.polynomial 20, [12, 65, 44], ⟨18, true, (352927/1000000)⟩⟩, ⟨.polynomial 54, [66, 36, 11], ⟨69, false, (644173/1000000)⟩⟩, ⟨.polynomial 49, [6, 61, 44], ⟨278, true, (39659/125000)⟩⟩, ⟨.polynomial 22, [55, 23], ⟨38, true, (62851/500000)⟩⟩, ⟨.polynomial 50, [21, 35], ⟨357, true, (10513/62500)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (10513/62500)⟩, ⟨38, true, (62851/500000)⟩, ⟨278, true, (39659/125000)⟩, ⟨69, false, (644173/1000000)⟩, ⟨18, true, (352927/1000000)⟩, ⟨578, false, (470481/1000000)⟩, ⟨56, false, (632039/1000000)⟩, ⟨25, true, (310133/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [23], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [43, 53, 71, 12, 77, 24, 69], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 30, 31, 75, 73, 53, 22], ⟨179, true, (124893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [44, 34, 27, 76, 22, 72], ⟨79, true, (12151/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [45, 35, 28, 77, 49, 40, 65], ⟨347, false, (603437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [46, 36, 29, 78, 48, 38], ⟨378, false, (3447/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 52, 2, 35, 32, 36, 60], ⟨457, true, (2659/20000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 53, 3, 36, 79, 23, 25], ⟨578, true, (11503/50000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (11503/50000)⟩, ⟨457, true, (2659/20000)⟩, ⟨378, false, (3447/8000)⟩, ⟨347, false, (603437/1000000)⟩, ⟨79, true, (12151/100000)⟩, ⟨179, true, (124893/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 55, 78, 37, 34, 1, 63], ⟨456, true, (27309/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [34, 56, 79, 38, 78, 21], ⟨689, true, (2183/15625)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [49, 62, 74, 76, 17, 36, 82], ⟨56, true, (91271/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 63, 75, 77, 19, 85, 35], ⟨67, true, (128389/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [51, 64, 76, 78, 77, 5, 4], ⟨567, true, (58971/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 23, 27, 78, 79, 4, 34], ⟨467, true, (7723/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 0, 74, 76, 13, 81, 28], ⟨126, true, (221847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 25, 28, 15, 91, 22, 90], ⟨27, true, (7819/62500)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (7819/62500)⟩, ⟨126, true, (221847/1000000)⟩, ⟨467, true, (7723/62500)⟩, ⟨567, true, (58971/500000)⟩, ⟨67, true, (128389/1000000)⟩, ⟨56, true, (91271/250000)⟩, ⟨689, true, (2183/15625)⟩, ⟨456, true, (27309/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 63, 75, 76, 49, 21], ⟨568, false, (367753/1000000)⟩⟩, ⟨.polynomial 26, [1, 90, 82], ⟨25, true, (4861/15625)⟩⟩, ⟨.polynomial 27, [92, 91, 11], ⟨45, true, (6379/20000)⟩⟩, ⟨.polynomial 0, [60, 92, 11], ⟨78, false, (110687/200000)⟩⟩, ⟨.polynomial 29, [8, 90, 67], ⟨78, true, (314389/1000000)⟩⟩, ⟨.polynomial 30, [19, 87, 83], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 31, [7, 86, 71], ⟨128, true, (407847/1000000)⟩⟩, ⟨.polynomial 34, [82, 81, 13], ⟨389, true, (20357/62500)⟩⟩]
def state21 : List Endpoint := [⟨389, true, (20357/62500)⟩, ⟨128, true, (407847/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (314389/1000000)⟩, ⟨78, false, (110687/200000)⟩, ⟨45, true, (6379/20000)⟩, ⟨25, true, (4861/15625)⟩, ⟨568, false, (367753/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨389, true, (20357/62500)⟩, ⟨128, true, (407847/1000000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (314389/1000000)⟩, ⟨78, false, (110687/200000)⟩, ⟨45, true, (6379/20000)⟩, ⟨25, true, (4861/15625)⟩, ⟨568, false, (367753/1000000)⟩, ⟨467, true, (7723/62500)⟩, ⟨567, true, (58971/500000)⟩, ⟨67, true, (128389/1000000)⟩, ⟨56, true, (91271/250000)⟩, ⟨456, true, (27309/200000)⟩, ⟨578, true, (11503/50000)⟩, ⟨179, true, (124893/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨38, true, (62851/500000)⟩, ⟨278, true, (39659/125000)⟩, ⟨18, true, (352927/1000000)⟩, ⟨157, true, (103523/1000000)⟩, ⟨789, true, (75211/500000)⟩, ⟨59, true, (16757/125000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (6561515159/7875125000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 21, 23, 25, 26, 28, 34, 36, 43, 51, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [43, 8, 40], ⟨146, true, (4837/15625)⟩⟩, ⟨.polynomial 36, [20, 10, 41], ⟨156, true, (62893/200000)⟩⟩, ⟨.polynomial 37, [21, 15, 40], ⟨158, true, (426583/1000000)⟩⟩, ⟨.polynomial 38, [43, 17, 39], ⟨169, true, (310893/1000000)⟩⟩, ⟨.polynomial 39, [42, 18, 24], ⟨189, true, (73663/200000)⟩⟩, ⟨.polynomial 1, [70, 67, 11, 21, 39], ⟨28, true, (118253/1000000)⟩⟩, ⟨.polynomial 40, [68, 67, 27, 24, 36], ⟨15, true, (25523/200000)⟩⟩, ⟨.polynomial 41, [12, 48, 0, 51, 30], ⟨59, true, (3393/25000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (3393/25000)⟩, ⟨15, true, (25523/200000)⟩, ⟨28, true, (118253/1000000)⟩, ⟨189, true, (73663/200000)⟩, ⟨169, true, (310893/1000000)⟩, ⟨158, true, (426583/1000000)⟩, ⟨156, true, (62893/200000)⟩, ⟨146, true, (4837/15625)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [53, 49, 52, 5, 31], ⟨589, true, (19739/125000)⟩⟩, ⟨.polynomial 44, [20, 48, 69, 7, 16], ⟨16, true, (171849/1000000)⟩⟩, ⟨.polynomial 45, [72, 47, 70, 23, 14], ⟨568, true, (1941/12500)⟩⟩, ⟨.polynomial 51, [71, 31, 70, 48, 15], ⟨689, true, (141897/1000000)⟩⟩, ⟨.polynomial 52, [50, 18, 29, 5, 13, 75, 43], ⟨127, true, (122477/1000000)⟩⟩, ⟨.polynomial 11, [60, 5, 13, 76, 59, 75, 47], ⟨789, true, (151397/1000000)⟩⟩, ⟨.polynomial 14, [20, 56, 76, 70, 8, 26, 41], ⟨46, true, (66383/500000)⟩⟩, ⟨.polynomial 47, [33, 37, 10, 78, 76, 28, 45], ⟨157, true, (52757/500000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (52757/500000)⟩, ⟨46, true, (66383/500000)⟩, ⟨789, true, (151397/1000000)⟩, ⟨127, true, (122477/1000000)⟩, ⟨689, true, (141897/1000000)⟩, ⟨568, true, (1941/12500)⟩, ⟨16, true, (171849/1000000)⟩, ⟨589, true, (19739/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [18, 56, 73, 66, 31, 24, 41], ⟨267, true, (26423/200000)⟩⟩, ⟨.polynomial 53, [23, 54, 72, 77, 80, 71, 24], ⟨27, true, (125711/1000000)⟩⟩, ⟨.polynomial 16, [0, 81, 73], ⟨25, true, (311711/1000000)⟩⟩, ⟨.polynomial 18, [50, 79, 8], ⟨56, false, (125643/200000)⟩⟩, ⟨.polynomial 19, [83, 51, 23], ⟨578, false, (234553/500000)⟩⟩, ⟨.polynomial 20, [11, 81, 60], ⟨18, true, (357849/1000000)⟩⟩, ⟨.polynomial 54, [82, 52, 10], ⟨69, false, (320799/500000)⟩⟩, ⟨.polynomial 49, [6, 77, 60], ⟨278, true, (63623/200000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (63623/200000)⟩, ⟨69, false, (320799/500000)⟩, ⟨18, true, (357849/1000000)⟩, ⟨578, false, (234553/500000)⟩, ⟨56, false, (125643/200000)⟩, ⟨25, true, (311711/1000000)⟩, ⟨27, true, (125711/1000000)⟩, ⟨267, true, (26423/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [71, 28], ⟨38, true, (128063/1000000)⟩⟩, ⟨.polynomial 24, [27], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [58, 68, 86, 11, 91, 28, 84], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 36, 37, 90, 88, 68, 23], ⟨179, true, (15657/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [59, 41, 31, 91, 20, 87], ⟨79, true, (122317/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [60, 42, 32, 92, 64, 55, 80], ⟨347, false, (602859/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 43, 33, 93, 63, 54], ⟨378, false, (430831/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [8, 67, 2, 41, 36, 43, 75], ⟨457, true, (134053/1000000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (134053/1000000)⟩, ⟨378, false, (430831/1000000)⟩, ⟨347, false, (602859/1000000)⟩, ⟨79, true, (122317/1000000)⟩, ⟨179, true, (15657/125000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (128063/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨457, true, (134053/1000000)⟩, ⟨378, false, (430831/1000000)⟩, ⟨347, false, (602859/1000000)⟩, ⟨79, true, (122317/1000000)⟩, ⟨179, true, (15657/125000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (128063/1000000)⟩, ⟨278, true, (63623/200000)⟩, ⟨69, false, (320799/500000)⟩, ⟨18, true, (357849/1000000)⟩, ⟨578, false, (234553/500000)⟩, ⟨25, true, (311711/1000000)⟩, ⟨27, true, (125711/1000000)⟩, ⟨157, true, (52757/500000)⟩, ⟨789, true, (151397/1000000)⟩, ⟨127, true, (122477/1000000)⟩, ⟨568, true, (1941/12500)⟩, ⟨589, true, (19739/125000)⟩, ⟨59, true, (3393/25000)⟩, ⟨146, true, (4837/15625)⟩, ⟨78, true, (314389/1000000)⟩, ⟨78, false, (110687/200000)⟩, ⟨45, true, (6379/20000)⟩, ⟨67, true, (128389/1000000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 21, 23, 24, 31, 35, 36, 37, 42, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [9, 37, 3, 24, 62, 17, 18], ⟨578, true, (116947/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 39, 61, 25, 24, 1, 47], ⟨456, true, (137867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [24, 40, 62, 26, 61, 17], ⟨689, true, (142061/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [34, 46, 57, 59, 15, 26, 65], ⟨56, true, (366599/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 47, 58, 60, 17, 68, 25], ⟨67, true, (25761/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [36, 48, 59, 61, 60, 5, 4], ⟨567, true, (59319/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [36, 20, 22, 61, 62, 4, 26], ⟨467, true, (124023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 0, 58, 59, 13, 64, 23], ⟨126, true, (44739/200000)⟩⟩]
def state26 : List Endpoint := [⟨126, true, (44739/200000)⟩, ⟨467, true, (124023/1000000)⟩, ⟨567, true, (59319/500000)⟩, ⟨67, true, (25761/200000)⟩, ⟨56, true, (366599/1000000)⟩, ⟨689, true, (142061/1000000)⟩, ⟨456, true, (137867/1000000)⟩, ⟨578, true, (116947/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 46, 58, 59, 35, 19], ⟨568, false, (366961/1000000)⟩⟩, ⟨.polynomial 27, [73, 72, 9], ⟨45, true, (320053/1000000)⟩⟩, ⟨.polynomial 0, [43, 73, 9], ⟨78, false, (549601/1000000)⟩⟩, ⟨.polynomial 29, [6, 71, 49], ⟨78, true, (62961/200000)⟩⟩, ⟨.polynomial 30, [17, 68, 64], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 31, [5, 67, 53], ⟨128, true, (81939/200000)⟩⟩, ⟨.polynomial 34, [64, 63, 11], ⟨389, true, (328061/1000000)⟩⟩, ⟨.polynomial 35, [59, 8, 56], ⟨146, true, (310023/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (310023/1000000)⟩, ⟨389, true, (328061/1000000)⟩, ⟨128, true, (81939/200000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (62961/200000)⟩, ⟨78, false, (549601/1000000)⟩, ⟨45, true, (320053/1000000)⟩, ⟨568, false, (366961/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [30, 10, 57], ⟨156, true, (9911/31250)⟩⟩, ⟨.polynomial 37, [31, 16, 56], ⟨158, true, (54051/125000)⟩⟩, ⟨.polynomial 38, [59, 22, 55], ⟨169, true, (38907/125000)⟩⟩, ⟨.polynomial 39, [58, 23, 34], ⟨189, true, (369653/1000000)⟩⟩, ⟨.polynomial 1, [85, 82, 32, 27, 56], ⟨28, true, (5959/50000)⟩⟩, ⟨.polynomial 40, [83, 82, 40, 31, 53], ⟨15, true, (129047/1000000)⟩⟩, ⟨.polynomial 41, [12, 64, 0, 67, 48], ⟨59, true, (136491/1000000)⟩⟩, ⟨.polynomial 42, [69, 65, 68, 5, 49], ⟨589, true, (79841/500000)⟩⟩]
def state28 : List Endpoint := [⟨589, true, (79841/500000)⟩, ⟨59, true, (136491/1000000)⟩, ⟨15, true, (129047/1000000)⟩, ⟨28, true, (5959/50000)⟩, ⟨189, true, (369653/1000000)⟩, ⟨169, true, (38907/125000)⟩, ⟨158, true, (54051/125000)⟩, ⟨156, true, (9911/31250)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [20, 64, 84, 7, 15], ⟨16, true, (34657/200000)⟩⟩, ⟨.polynomial 45, [87, 63, 85, 24, 14], ⟨568, true, (39253/250000)⟩⟩, ⟨.polynomial 51, [86, 41, 85, 64, 15], ⟨689, true, (35763/250000)⟩⟩, ⟨.polynomial 52, [66, 39, 35, 5, 13, 90, 60], ⟨127, true, (6169/50000)⟩⟩, ⟨.polynomial 11, [76, 5, 13, 91, 75, 90, 64], ⟨789, true, (37973/250000)⟩⟩, ⟨.polynomial 14, [41, 72, 91, 85, 8, 27, 58], ⟨46, true, (66589/500000)⟩⟩, ⟨.polynomial 47, [40, 55, 10, 93, 91, 29, 62], ⟨157, true, (13331/125000)⟩⟩, ⟨.polynomial 48, [18, 72, 88, 82, 37, 24, 59], ⟨267, true, (132327/1000000)⟩⟩]
def state29 : List Endpoint := [⟨267, true, (132327/1000000)⟩, ⟨157, true, (13331/125000)⟩, ⟨46, true, (66589/500000)⟩, ⟨789, true, (37973/250000)⟩, ⟨127, true, (6169/50000)⟩, ⟨689, true, (35763/250000)⟩, ⟨568, true, (39253/250000)⟩, ⟨16, true, (34657/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨267, true, (132327/1000000)⟩, ⟨157, true, (13331/125000)⟩, ⟨46, true, (66589/500000)⟩, ⟨789, true, (37973/250000)⟩, ⟨127, true, (6169/50000)⟩, ⟨689, true, (35763/250000)⟩, ⟨568, true, (39253/250000)⟩, ⟨16, true, (34657/200000)⟩, ⟨589, true, (79841/500000)⟩, ⟨59, true, (136491/1000000)⟩, ⟨169, true, (38907/125000)⟩, ⟨146, true, (310023/1000000)⟩, ⟨128, true, (81939/200000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (62961/200000)⟩, ⟨78, false, (549601/1000000)⟩, ⟨45, true, (320053/1000000)⟩, ⟨568, false, (366961/1000000)⟩, ⟨567, true, (59319/500000)⟩, ⟨67, true, (25761/200000)⟩, ⟨456, true, (137867/1000000)⟩, ⟨578, true, (116947/500000)⟩, ⟨25, true, (311711/1000000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 16, 18, 19, 20, 21, 22, 23, 26, 27, 30, 31, 44, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 53, [22, 36, 53, 58, 61, 52, 17], ⟨27, true, (15767/125000)⟩⟩, ⟨.polynomial 16, [0, 62, 54], ⟨25, true, (39017/125000)⟩⟩, ⟨.polynomial 18, [33, 60, 8], ⟨56, false, (626483/1000000)⟩⟩, ⟨.polynomial 19, [64, 34, 17], ⟨578, false, (46869/100000)⟩⟩, ⟨.polynomial 20, [11, 62, 42], ⟨18, true, (71857/200000)⟩⟩, ⟨.polynomial 54, [63, 35, 10], ⟨69, false, (640443/1000000)⟩⟩, ⟨.polynomial 49, [6, 58, 42], ⟨278, true, (318327/1000000)⟩⟩, ⟨.polynomial 22, [53, 22], ⟨38, true, (32277/250000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (32277/250000)⟩, ⟨278, true, (318327/1000000)⟩, ⟨69, false, (640443/1000000)⟩, ⟨18, true, (71857/200000)⟩, ⟨578, false, (46869/100000)⟩, ⟨56, false, (626483/1000000)⟩, ⟨25, true, (39017/125000)⟩, ⟨27, true, (15767/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [21], ⟨123, true, (305203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [41, 50, 67, 11, 72, 22, 65], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 28, 29, 71, 69, 50, 20], ⟨179, true, (125399/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [42, 32, 25, 72, 20, 68], ⟨79, true, (122659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [43, 33, 26, 73, 45, 37], ⟨378, false, (430817/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 48, 1, 32, 29, 33, 56], ⟨457, true, (134563/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 49, 2, 33, 74, 20, 22], ⟨578, true, (117763/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [30, 51, 73, 34, 31, 1, 59], ⟨456, true, (138453/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (138453/1000000)⟩, ⟨578, true, (117763/500000)⟩, ⟨457, true, (134563/1000000)⟩, ⟨378, false, (430817/1000000)⟩, ⟨79, true, (122659/1000000)⟩, ⟨179, true, (125399/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨123, true, (305203/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 52, 74, 35, 73, 19], ⟨689, true, (4473/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [46, 58, 69, 71, 15, 33, 77], ⟨56, true, (18353/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [47, 59, 70, 72, 17, 80, 32], ⟨67, true, (32231/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [48, 60, 71, 73, 72, 5, 4], ⟨567, true, (5947/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [48, 21, 24, 73, 74, 4, 31], ⟨467, true, (124211/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [8, 57, 69, 70, 12, 25, 33], ⟨126, true, (56109/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 58, 70, 71, 47, 18], ⟨568, false, (366721/1000000)⟩⟩, ⟨.polynomial 27, [85, 84, 9], ⟨45, true, (320563/1000000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (320563/1000000)⟩, ⟨568, false, (366721/1000000)⟩, ⟨126, true, (56109/250000)⟩, ⟨467, true, (124211/1000000)⟩, ⟨567, true, (5947/50000)⟩, ⟨67, true, (32231/250000)⟩, ⟨56, true, (18353/50000)⟩, ⟨689, true, (4473/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 0, [55, 85, 9], ⟨78, false, (547969/1000000)⟩⟩, ⟨.polynomial 29, [6, 83, 61], ⟨78, true, (78731/250000)⟩⟩, ⟨.polynomial 30, [16, 80, 76], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 31, [5, 79, 65], ⟨128, true, (102609/250000)⟩⟩, ⟨.polynomial 34, [76, 75, 11], ⟨389, true, (20571/62500)⟩⟩, ⟨.polynomial 35, [71, 8, 68], ⟨146, true, (310211/1000000)⟩⟩, ⟨.polynomial 36, [31, 10, 69], ⟨156, true, (79647/250000)⟩⟩, ⟨.polynomial 37, [32, 16, 68], ⟨158, true, (217587/500000)⟩⟩]
def state33 : List Endpoint := [⟨158, true, (217587/500000)⟩, ⟨156, true, (79647/250000)⟩, ⟨146, true, (310211/1000000)⟩, ⟨389, true, (20571/62500)⟩, ⟨128, true, (102609/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (78731/250000)⟩, ⟨78, false, (547969/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 38, [71, 21, 67], ⟨169, true, (311399/1000000)⟩⟩, ⟨.polynomial 39, [70, 22, 36], ⟨189, true, (370291/1000000)⟩⟩, ⟨.polynomial 1, [97, 94, 32, 26, 68], ⟨28, true, (59807/500000)⟩⟩, ⟨.polynomial 40, [95, 94, 44, 30, 65], ⟨15, true, (25917/200000)⟩⟩, ⟨.polynomial 3, [97, 93, 45, 10, 67], ⟨79, true, (122677/1000000)⟩⟩, ⟨.polynomial 41, [13, 77, 1, 80, 61], ⟨59, true, (136809/1000000)⟩⟩, ⟨.polynomial 42, [82, 78, 81, 6, 62], ⟨589, true, (160523/1000000)⟩⟩, ⟨.polynomial 44, [21, 77, 97, 8, 16], ⟨16, true, (173879/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (173879/1000000)⟩, ⟨589, true, (160523/1000000)⟩, ⟨59, true, (136809/1000000)⟩, ⟨79, true, (122677/1000000)⟩, ⟨15, true, (25917/200000)⟩, ⟨28, true, (59807/500000)⟩, ⟨189, true, (370291/1000000)⟩, ⟨169, true, (311399/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨16, true, (173879/1000000)⟩, ⟨589, true, (160523/1000000)⟩, ⟨59, true, (136809/1000000)⟩, ⟨79, true, (122677/1000000)⟩, ⟨15, true, (25917/200000)⟩, ⟨28, true, (59807/500000)⟩, ⟨189, true, (370291/1000000)⟩, ⟨169, true, (311399/1000000)⟩, ⟨146, true, (310211/1000000)⟩, ⟨389, true, (20571/62500)⟩, ⟨128, true, (102609/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (78731/250000)⟩, ⟨78, false, (547969/1000000)⟩, ⟨45, true, (320563/1000000)⟩, ⟨568, false, (366721/1000000)⟩, ⟨467, true, (124211/1000000)⟩, ⟨567, true, (5947/50000)⟩, ⟨67, true, (32231/250000)⟩, ⟨456, true, (138453/1000000)⟩, ⟨578, true, (117763/500000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨278, true, (318327/1000000)⟩, ⟨18, true, (71857/200000)⟩, ⟨25, true, (39017/125000)⟩, ⟨789, true, (37973/250000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 31, 33, 35, 38, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 45, [63, 39, 61, 20, 13], ⟨568, true, (39439/250000)⟩⟩, ⟨.polynomial 51, [62, 26, 61, 40, 14], ⟨689, true, (71781/500000)⟩⟩, ⟨.polynomial 52, [42, 26, 24, 6, 12, 66, 36], ⟨127, true, (123731/1000000)⟩⟩, ⟨.polynomial 11, [52, 5, 12, 67, 51, 66, 40], ⟨789, true, (152107/1000000)⟩⟩, ⟨.polynomial 14, [28, 48, 67, 61, 9, 23, 34], ⟨46, true, (133383/1000000)⟩⟩, ⟨.polynomial 47, [28, 31, 11, 69, 67, 25, 38], ⟨157, true, (5353/50000)⟩⟩, ⟨.polynomial 48, [17, 48, 64, 58, 27, 22, 35], ⟨267, true, (132399/1000000)⟩⟩, ⟨.polynomial 53, [31, 46, 63, 68, 71, 62, 22], ⟨27, true, (63163/500000)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (63163/500000)⟩, ⟨267, true, (132399/1000000)⟩, ⟨157, true, (5353/50000)⟩, ⟨46, true, (133383/1000000)⟩, ⟨789, true, (152107/1000000)⟩, ⟨127, true, (123731/1000000)⟩, ⟨689, true, (71781/500000)⟩, ⟨568, true, (39439/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 16, [0, 72, 64], ⟨25, true, (156163/500000)⟩⟩, ⟨.polynomial 18, [43, 70, 8], ⟨56, false, (625739/1000000)⟩⟩, ⟨.polynomial 19, [74, 44, 22], ⟨578, false, (468571/1000000)⟩⟩, ⟨.polynomial 20, [11, 72, 52], ⟨18, true, (359879/1000000)⟩⟩, ⟨.polynomial 55, [30, 15, 50], ⟨69, true, (344601/1000000)⟩⟩, ⟨.polynomial 54, [74, 46, 11], ⟨69, false, (639933/1000000)⟩⟩, ⟨.polynomial 49, [7, 69, 53], ⟨278, true, (318399/1000000)⟩⟩, ⟨.polynomial 24, [26], ⟨123, true, (38151/125000)⟩⟩]
def state36 : List Endpoint := [⟨123, true, (38151/125000)⟩, ⟨278, true, (318399/1000000)⟩, ⟨69, false, (639933/1000000)⟩, ⟨69, true, (344601/1000000)⟩, ⟨18, true, (359879/1000000)⟩, ⟨578, false, (468571/1000000)⟩, ⟨56, false, (625739/1000000)⟩, ⟨25, true, (156163/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 60, 77, 11, 82, 27, 75], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 34, 35, 81, 79, 60, 24], ⟨179, true, (125459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [52, 38, 30, 82, 20, 78], ⟨79, true, (122791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 39, 31, 83, 55, 47], ⟨378, false, (430813/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 58, 1, 38, 34, 39, 66], ⟨457, true, (16849/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 59, 2, 39, 84, 20, 22], ⟨578, true, (59061/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [35, 61, 83, 40, 36, 1, 69], ⟨456, true, (69357/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [36, 62, 84, 41, 83, 19], ⟨689, true, (143599/1000000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (143599/1000000)⟩, ⟨456, true, (69357/500000)⟩, ⟨578, true, (59061/250000)⟩, ⟨457, true, (16849/125000)⟩, ⟨378, false, (430813/1000000)⟩, ⟨79, true, (122791/1000000)⟩, ⟨179, true, (125459/1000000)⟩, ⟨236, true, (119209/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨689, true, (143599/1000000)⟩, ⟨456, true, (69357/500000)⟩, ⟨578, true, (59061/250000)⟩, ⟨457, true, (16849/125000)⟩, ⟨378, false, (430813/1000000)⟩, ⟨179, true, (125459/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨278, true, (318399/1000000)⟩, ⟨69, true, (344601/1000000)⟩, ⟨18, true, (359879/1000000)⟩, ⟨578, false, (468571/1000000)⟩, ⟨25, true, (156163/500000)⟩, ⟨27, true, (63163/500000)⟩, ⟨157, true, (5353/50000)⟩, ⟨789, true, (152107/1000000)⟩, ⟨127, true, (123731/1000000)⟩, ⟨59, true, (136809/1000000)⟩, ⟨146, true, (310211/1000000)⟩, ⟨128, true, (102609/250000)⟩, ⟨78, true, (78731/250000)⟩, ⟨45, true, (320563/1000000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 20, 21, 26, 32, 34, 36, 38, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [28, 0, 9, 54, 29, 17], ⟨56, false, (625379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [28, 39, 50, 52, 13, 22, 57], ⟨56, true, (91817/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [29, 40, 51, 53, 15, 60, 22], ⟨67, true, (128967/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [30, 41, 52, 54, 53, 6, 5], ⟨567, true, (119073/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [30, 18, 20, 54, 55, 5, 22], ⟨467, true, (124291/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [9, 38, 50, 51, 12, 21, 24], ⟨126, true, (224797/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 39, 51, 52, 30, 17], ⟨568, false, (366653/1000000)⟩⟩, ⟨.polynomial 27, [65, 64, 10], ⟨45, true, (40099/125000)⟩⟩]
def state38 : List Endpoint := [⟨45, true, (40099/125000)⟩, ⟨568, false, (366653/1000000)⟩, ⟨126, true, (224797/1000000)⟩, ⟨467, true, (124291/1000000)⟩, ⟨567, true, (119073/1000000)⟩, ⟨67, true, (128967/1000000)⟩, ⟨56, true, (91817/250000)⟩, ⟨56, false, (625379/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 0, [37, 65, 10], ⟨78, false, (547251/1000000)⟩⟩, ⟨.polynomial 29, [6, 63, 42], ⟨78, true, (314967/1000000)⟩⟩, ⟨.polynomial 30, [16, 61, 57], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 31, [5, 60, 46], ⟨128, true, (410797/1000000)⟩⟩, ⟨.polynomial 34, [57, 56, 12], ⟨389, true, (329599/1000000)⟩⟩, ⟨.polynomial 35, [52, 8, 49], ⟨146, true, (310291/1000000)⟩⟩, ⟨.polynomial 36, [28, 10, 50], ⟨156, true, (319133/1000000)⟩⟩, ⟨.polynomial 37, [29, 17, 49], ⟨158, true, (27269/62500)⟩⟩]
def state39 : List Endpoint := [⟨158, true, (27269/62500)⟩, ⟨156, true, (319133/1000000)⟩, ⟨146, true, (310291/1000000)⟩, ⟨389, true, (329599/1000000)⟩, ⟨128, true, (410797/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (314967/1000000)⟩, ⟨78, false, (547251/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 38, [52, 21, 48], ⟨169, true, (311459/1000000)⟩⟩, ⟨.polynomial 39, [51, 22, 32], ⟨189, true, (185283/500000)⟩⟩, ⟨.polynomial 40, [74, 73, 35, 28, 46], ⟨15, true, (8113/62500)⟩⟩, ⟨.polynomial 3, [76, 72, 36, 9, 48], ⟨79, true, (61399/500000)⟩⟩, ⟨.polynomial 41, [12, 57, 1, 60, 43], ⟨59, true, (136947/1000000)⟩⟩, ⟨.polynomial 42, [62, 58, 61, 5, 44], ⟨589, true, (80433/500000)⟩⟩, ⟨.polynomial 44, [20, 57, 76, 7, 15], ⟨16, true, (87051/500000)⟩⟩, ⟨.polynomial 45, [79, 56, 77, 25, 14], ⟨568, true, (31617/200000)⟩⟩]
def state40 : List Endpoint := [⟨568, true, (31617/200000)⟩, ⟨16, true, (87051/500000)⟩, ⟨589, true, (80433/500000)⟩, ⟨59, true, (136947/1000000)⟩, ⟨79, true, (61399/500000)⟩, ⟨15, true, (8113/62500)⟩, ⟨189, true, (185283/500000)⟩, ⟨169, true, (311459/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [78, 39, 77, 57, 15], ⟨689, true, (143787/1000000)⟩⟩, ⟨.polynomial 52, [59, 37, 33, 6, 13, 82, 54], ⟨127, true, (123881/1000000)⟩⟩, ⟨.polynomial 11, [69, 5, 13, 83, 68, 82, 57], ⟨789, true, (761/5000)⟩⟩, ⟨.polynomial 47, [37, 49, 9, 84, 82, 29, 55], ⟨157, true, (26809/250000)⟩⟩, ⟨.polynomial 48, [17, 64, 80, 74, 35, 23, 53], ⟨267, true, (33107/250000)⟩⟩, ⟨.polynomial 53, [41, 62, 79, 83, 86, 78, 22], ⟨27, true, (63199/500000)⟩⟩, ⟨.polynomial 16, [0, 87, 80], ⟨25, true, (156199/500000)⟩⟩, ⟨.polynomial 19, [88, 60, 21], ⟨578, false, (29283/62500)⟩⟩]
def state41 : List Endpoint := [⟨578, false, (29283/62500)⟩, ⟨25, true, (156199/500000)⟩, ⟨27, true, (63199/500000)⟩, ⟨267, true, (33107/250000)⟩, ⟨157, true, (26809/250000)⟩, ⟨789, true, (761/5000)⟩, ⟨127, true, (123881/1000000)⟩, ⟨689, true, (143787/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 20, [9, 86, 67], ⟨18, true, (180051/500000)⟩⟩, ⟨.polynomial 55, [30, 13, 65], ⟨69, true, (68953/200000)⟩⟩, ⟨.polynomial 54, [88, 62, 9], ⟨69, false, (159927/250000)⟩⟩, ⟨.polynomial 49, [6, 84, 68], ⟨278, true, (79607/250000)⟩⟩, ⟨.polynomial 24, [25], ⟨123, true, (305209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [36, 33, 34, 94, 92, 74, 20], ⟨179, true, (62743/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [67, 40, 28, 95, 17, 91], ⟨79, true, (3839/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [68, 41, 29, 96, 69, 63], ⟨378, false, (107703/250000)⟩⟩]
def state42 : List Endpoint := [⟨378, false, (107703/250000)⟩, ⟨79, true, (3839/31250)⟩, ⟨179, true, (62743/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨278, true, (79607/250000)⟩, ⟨69, false, (159927/250000)⟩, ⟨69, true, (68953/200000)⟩, ⟨18, true, (180051/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨378, false, (107703/250000)⟩, ⟨79, true, (3839/31250)⟩, ⟨179, true, (62743/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨278, true, (79607/250000)⟩, ⟨69, false, (159927/250000)⟩, ⟨69, true, (68953/200000)⟩, ⟨18, true, (180051/500000)⟩, ⟨578, false, (29283/62500)⟩, ⟨25, true, (156199/500000)⟩, ⟨27, true, (63199/500000)⟩, ⟨157, true, (26809/250000)⟩, ⟨789, true, (761/5000)⟩, ⟨127, true, (123881/1000000)⟩, ⟨568, true, (31617/200000)⟩, ⟨589, true, (80433/500000)⟩, ⟨59, true, (136947/1000000)⟩, ⟨146, true, (310291/1000000)⟩, ⟨128, true, (410797/1000000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (314967/1000000)⟩, ⟨78, false, (547251/1000000)⟩, ⟨45, true, (40099/125000)⟩, ⟨67, true, (128967/1000000)⟩, ⟨456, true, (69357/500000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 26, 28, 29, 30, 31, 32, 37, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [5, 35, 1, 23, 22, 24, 43], ⟨457, true, (67447/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 36, 2, 24, 60, 15, 16], ⟨578, true, (59139/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 38, 59, 25, 24, 1, 46], ⟨456, true, (13883/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [24, 39, 60, 26, 59, 15], ⟨689, true, (143803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [35, 0, 10, 61, 36, 20], ⟨56, false, (625161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [35, 46, 57, 59, 14, 27, 64], ⟨56, true, (45919/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [36, 47, 58, 60, 16, 67, 26], ⟨67, true, (128983/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [37, 48, 59, 61, 60, 6, 5], ⟨567, true, (29783/250000)⟩⟩]
def state43 : List Endpoint := [⟨567, true, (29783/250000)⟩, ⟨67, true, (128983/1000000)⟩, ⟨56, true, (45919/125000)⟩, ⟨56, false, (625161/1000000)⟩, ⟨689, true, (143803/1000000)⟩, ⟨456, true, (13883/100000)⟩, ⟨578, true, (59139/250000)⟩, ⟨457, true, (67447/500000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [37, 19, 21, 61, 62, 5, 25], ⟨467, true, (4973/40000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [9, 45, 57, 58, 12, 22, 27], ⟨126, true, (224961/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 46, 58, 59, 37, 18], ⟨568, false, (91657/250000)⟩⟩, ⟨.polynomial 27, [72, 71, 10], ⟨45, true, (160447/500000)⟩⟩, ⟨.polynomial 0, [44, 72, 10], ⟨78, false, (546939/1000000)⟩⟩, ⟨.polynomial 29, [6, 70, 49], ⟨78, true, (314983/1000000)⟩⟩, ⟨.polynomial 31, [4, 66, 52], ⟨128, true, (410961/1000000)⟩⟩, ⟨.polynomial 34, [63, 62, 11], ⟨389, true, (329803/1000000)⟩⟩]
def state44 : List Endpoint := [⟨389, true, (329803/1000000)⟩, ⟨128, true, (410961/1000000)⟩, ⟨78, true, (314983/1000000)⟩, ⟨78, false, (546939/1000000)⟩, ⟨45, true, (160447/500000)⟩, ⟨568, false, (91657/250000)⟩, ⟨126, true, (224961/1000000)⟩, ⟨467, true, (4973/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 35, [58, 7, 55], ⟨146, true, (12413/40000)⟩⟩, ⟨.polynomial 36, [28, 9, 56], ⟨156, true, (39921/125000)⟩⟩, ⟨.polynomial 37, [29, 16, 55], ⟨158, true, (54599/125000)⟩⟩, ⟨.polynomial 38, [58, 21, 54], ⟨169, true, (155743/500000)⟩⟩, ⟨.polynomial 39, [57, 22, 32], ⟨189, true, (185343/500000)⟩⟩, ⟨.polynomial 40, [80, 79, 37, 28, 52], ⟨15, true, (1299/10000)⟩⟩, ⟨.polynomial 41, [10, 62, 0, 65, 48], ⟨59, true, (68503/500000)⟩⟩, ⟨.polynomial 42, [67, 63, 66, 4, 49], ⟨589, true, (32203/200000)⟩⟩]
def state45 : List Endpoint := [⟨589, true, (32203/200000)⟩, ⟨59, true, (68503/500000)⟩, ⟨15, true, (1299/10000)⟩, ⟨189, true, (185343/500000)⟩, ⟨169, true, (155743/500000)⟩, ⟨158, true, (54599/125000)⟩, ⟨156, true, (39921/125000)⟩, ⟨146, true, (12413/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 44, [18, 62, 81, 6, 13], ⟨16, true, (34839/200000)⟩⟩, ⟨.polynomial 45, [84, 61, 82, 23, 12], ⟨568, true, (158229/1000000)⟩⟩, ⟨.polynomial 51, [83, 38, 82, 62, 13], ⟨689, true, (28777/200000)⟩⟩, ⟨.polynomial 52, [64, 36, 31, 5, 12, 87, 59], ⟨127, true, (15493/125000)⟩⟩, ⟨.polynomial 11, [74, 5, 12, 88, 73, 87, 62], ⟨789, true, (152241/1000000)⟩⟩, ⟨.polynomial 47, [36, 54, 8, 89, 87, 27, 60], ⟨157, true, (107309/1000000)⟩⟩, ⟨.polynomial 48, [49, 69, 85, 79, 33, 21, 58], ⟨267, true, (3311/25000)⟩⟩, ⟨.polynomial 53, [40, 67, 84, 88, 91, 83, 20], ⟨27, true, (5057/40000)⟩⟩]
def state46 : List Endpoint := [⟨27, true, (5057/40000)⟩, ⟨267, true, (3311/25000)⟩, ⟨157, true, (107309/1000000)⟩, ⟨789, true, (152241/1000000)⟩, ⟨127, true, (15493/125000)⟩, ⟨689, true, (28777/200000)⟩, ⟨568, true, (158229/1000000)⟩, ⟨16, true, (34839/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨27, true, (5057/40000)⟩, ⟨267, true, (3311/25000)⟩, ⟨157, true, (107309/1000000)⟩, ⟨789, true, (152241/1000000)⟩, ⟨127, true, (15493/125000)⟩, ⟨689, true, (28777/200000)⟩, ⟨568, true, (158229/1000000)⟩, ⟨16, true, (34839/200000)⟩, ⟨589, true, (32203/200000)⟩, ⟨59, true, (68503/500000)⟩, ⟨169, true, (155743/500000)⟩, ⟨146, true, (12413/40000)⟩, ⟨128, true, (410961/1000000)⟩, ⟨78, true, (314983/1000000)⟩, ⟨78, false, (546939/1000000)⟩, ⟨45, true, (160447/500000)⟩, ⟨567, true, (29783/250000)⟩, ⟨67, true, (128983/1000000)⟩, ⟨56, false, (625161/1000000)⟩, ⟨456, true, (13883/100000)⟩, ⟨578, true, (59139/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (123333105643/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 15, 17, 18, 19, 20, 24, 25, 27, 29, 30, 35, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 16, [0, 51, 45], ⟨25, true, (12497/40000)⟩⟩, ⟨.polynomial 19, [52, 29, 14], ⟨578, false, (14641/31250)⟩⟩, ⟨.polynomial 20, [9, 50, 35], ⟨18, true, (72039/200000)⟩⟩, ⟨.polynomial 54, [51, 30, 8], ⟨69, false, (63961/100000)⟩⟩, ⟨.polynomial 49, [5, 48, 35], ⟨278, true, (7961/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [23, 21, 22, 56, 54, 40, 15], ⟨179, true, (62751/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [34, 26, 19, 57, 15, 53], ⟨79, true, (122871/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [35, 27, 20, 58, 36, 31], ⟨378, false, (430811/1000000)⟩⟩]
def state47 : List Endpoint := [⟨378, false, (430811/1000000)⟩, ⟨79, true, (122871/1000000)⟩, ⟨179, true, (62751/500000)⟩, ⟨278, true, (7961/25000)⟩, ⟨69, false, (63961/100000)⟩, ⟨18, true, (72039/200000)⟩, ⟨578, false, (14641/31250)⟩, ⟨25, true, (12497/40000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 38, 1, 25, 23, 27, 46], ⟨457, true, (6747/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 39, 2, 26, 59, 15, 17], ⟨578, true, (59173/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [24, 41, 58, 27, 25, 1, 49], ⟨456, true, (138881/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [37, 47, 55, 57, 10, 26, 61], ⟨56, true, (183693/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 48, 56, 58, 12, 64, 25], ⟨67, true, (128989/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [39, 49, 57, 59, 58, 4, 3], ⟨567, true, (119157/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 16, 18, 59, 60, 3, 25], ⟨467, true, (6217/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [7, 46, 55, 56, 36, 19, 27], ⟨126, true, (28129/125000)⟩⟩]
def state48 : List Endpoint := [⟨126, true, (28129/125000)⟩, ⟨467, true, (6217/50000)⟩, ⟨567, true, (119157/1000000)⟩, ⟨67, true, (128989/1000000)⟩, ⟨56, true, (183693/500000)⟩, ⟨456, true, (138881/1000000)⟩, ⟨578, true, (59173/250000)⟩, ⟨457, true, (6747/50000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [8, 47, 56, 57, 40, 14], ⟨568, false, (366619/1000000)⟩⟩, ⟨.polynomial 27, [69, 68, 8], ⟨45, true, (16047/50000)⟩⟩, ⟨.polynomial 0, [46, 69, 8], ⟨78, false, (546803/1000000)⟩⟩, ⟨.polynomial 29, [6, 67, 50], ⟨78, true, (314989/1000000)⟩⟩, ⟨.polynomial 31, [4, 64, 53], ⟨128, true, (51379/125000)⟩⟩, ⟨.polynomial 35, [58, 6, 55], ⟨146, true, (15517/50000)⟩⟩, ⟨.polynomial 36, [24, 8, 56], ⟨156, true, (159733/500000)⟩⟩, ⟨.polynomial 37, [25, 13, 55], ⟨158, true, (437001/1000000)⟩⟩]
def state49 : List Endpoint := [⟨158, true, (437001/1000000)⟩, ⟨156, true, (159733/500000)⟩, ⟨146, true, (15517/50000)⟩, ⟨128, true, (51379/125000)⟩, ⟨78, true, (314989/1000000)⟩, ⟨78, false, (546803/1000000)⟩, ⟨45, true, (16047/50000)⟩, ⟨568, false, (366619/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 39, [56, 18, 27], ⟨189, true, (370743/1000000)⟩⟩, ⟨.polynomial 40, [75, 74, 34, 22, 52], ⟨15, true, (129939/1000000)⟩⟩, ⟨.polynomial 41, [8, 61, 0, 64, 49], ⟨59, true, (137031/1000000)⟩⟩, ⟨.polynomial 42, [66, 62, 65, 3, 50], ⟨589, true, (80539/500000)⟩⟩, ⟨.polynomial 44, [16, 61, 76, 5, 11], ⟨16, true, (174233/1000000)⟩⟩, ⟨.polynomial 45, [79, 60, 77, 19, 10], ⟨568, true, (158291/1000000)⟩⟩, ⟨.polynomial 51, [78, 33, 77, 61, 11], ⟨689, true, (17991/125000)⟩⟩, ⟨.polynomial 52, [63, 30, 26, 5, 10, 82, 59], ⟨127, true, (12397/100000)⟩⟩]
def state50 : List Endpoint := [⟨127, true, (12397/100000)⟩, ⟨689, true, (17991/125000)⟩, ⟨568, true, (158291/1000000)⟩, ⟨16, true, (174233/1000000)⟩, ⟨589, true, (80539/500000)⟩, ⟨59, true, (137031/1000000)⟩, ⟨15, true, (129939/1000000)⟩, ⟨189, true, (370743/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨127, true, (12397/100000)⟩, ⟨689, true, (17991/125000)⟩, ⟨568, true, (158291/1000000)⟩, ⟨16, true, (174233/1000000)⟩, ⟨589, true, (80539/500000)⟩, ⟨59, true, (137031/1000000)⟩, ⟨189, true, (370743/1000000)⟩, ⟨146, true, (15517/50000)⟩, ⟨78, true, (314989/1000000)⟩, ⟨78, false, (546803/1000000)⟩, ⟨45, true, (16047/50000)⟩, ⟨568, false, (366619/1000000)⟩, ⟨67, true, (128989/1000000)⟩, ⟨456, true, (138881/1000000)⟩, ⟨578, true, (59173/250000)⟩, ⟨378, false, (430811/1000000)⟩, ⟨18, true, (72039/200000)⟩, ⟨25, true, (12497/40000)⟩, ⟨579, true, (52183/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 10, 12, 13, 14, 15, 19, 21, 22, 24, 29, 31, 54, 55, 56, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 47, [16, 18, 6, 45, 43, 14, 23], ⟨157, true, (5367/50000)⟩⟩, ⟨.polynomial 53, [18, 27, 40, 43, 46, 39, 12], ⟨27, true, (25287/200000)⟩⟩, ⟨.polynomial 16, [0, 47, 41], ⟨25, true, (62487/200000)⟩⟩, ⟨.polynomial 19, [48, 27, 11], ⟨578, false, (234253/500000)⟩⟩, ⟨.polynomial 20, [7, 46, 31], ⟨18, true, (360233/1000000)⟩⟩, ⟨.polynomial 54, [47, 28, 6], ⟨69, false, (639567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [30, 20, 14, 51, 11, 47], ⟨79, true, (122881/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 32, 0, 19, 17, 20, 39], ⟨457, true, (1687/12500)⟩⟩]
def state51 : List Endpoint := [⟨457, true, (1687/12500)⟩, ⟨79, true, (122881/1000000)⟩, ⟨69, false, (639567/1000000)⟩, ⟨18, true, (360233/1000000)⟩, ⟨578, false, (234253/500000)⟩, ⟨25, true, (62487/200000)⟩, ⟨27, true, (25287/200000)⟩, ⟨157, true, (5367/50000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [2, 33, 1, 20, 52, 10, 12], ⟨578, true, (236751/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [18, 35, 51, 21, 19, 1, 42], ⟨456, true, (17363/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [32, 40, 48, 50, 7, 20, 54], ⟨56, true, (1837/5000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [33, 41, 49, 51, 9, 57, 19], ⟨67, true, (4031/31250)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [34, 42, 50, 52, 51, 4, 3], ⟨567, true, (1862/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 12, 13, 52, 53, 3, 20], ⟨467, true, (124347/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [29, 40, 48, 49, 34, 10], ⟨568, false, (73323/200000)⟩⟩, ⟨.polynomial 27, [61, 60, 7], ⟨45, true, (1003/3125)⟩⟩]
def state52 : List Endpoint := [⟨45, true, (1003/3125)⟩, ⟨568, false, (73323/200000)⟩, ⟨467, true, (124347/1000000)⟩, ⟨567, true, (1862/15625)⟩, ⟨67, true, (4031/31250)⟩, ⟨56, true, (1837/5000)⟩, ⟨456, true, (17363/125000)⟩, ⟨578, true, (236751/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨45, true, (1003/3125)⟩, ⟨568, false, (73323/200000)⟩, ⟨467, true, (124347/1000000)⟩, ⟨567, true, (1862/15625)⟩, ⟨67, true, (4031/31250)⟩, ⟨56, true, (1837/5000)⟩, ⟨578, true, (236751/1000000)⟩, ⟨18, true, (360233/1000000)⟩, ⟨157, true, (5367/50000)⟩, ⟨59, true, (137031/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 7, 11, 15, 21, 35, 39, 40, 42, 43, 44, 45, 47, 48, 52, 53, 56, 57, 58, 59, 60, 61] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 29, [4, 23, 13], ⟨78, true, (19687/62500)⟩⟩, ⟨.polynomial 35, [18, 3, 16], ⟨146, true, (310347/1000000)⟩⟩, ⟨.polynomial 36, [10, 5, 17], ⟨156, true, (79877/250000)⟩⟩, ⟨.polynomial 40, [28, 27, 12, 10, 14], ⟨15, true, (25991/200000)⟩⟩, ⟨.polynomial 41, [4, 20, 0, 22, 14], ⟨59, true, (68521/500000)⟩⟩, ⟨.polynomial 44, [10, 19, 28, 2, 6], ⟨16, true, (174249/1000000)⟩⟩, ⟨.polynomial 20, [0, 29, 20], ⟨18, true, (360249/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [19, 13, 6, 33, 2, 29], ⟨79, true, (61443/500000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (61443/500000)⟩, ⟨18, true, (360249/1000000)⟩, ⟨16, true, (174249/1000000)⟩, ⟨59, true, (68521/500000)⟩, ⟨15, true, (25991/200000)⟩, ⟨156, true, (79877/250000)⟩, ⟨146, true, (310347/1000000)⟩, ⟨78, true, (19687/62500)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-360249/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-310347/1000000),[])]
def factor5 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-19687/62500),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-61443/500000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (360249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((360249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (310347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((310347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (19687/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((19687/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (61443/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((61443/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(258123/500000)), ((31/251),(470329/1000000)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((440337/1000000),(852743/1000000)), ((210727/1000000),(141537/250000)), ((80759/500000),(288687/500000)), ((438497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(464221/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(258123/500000)), ((31/251),(470329/1000000)), ((267493/500000),(220/251)), ((267687/500000),(220/251)), ((267493/500000),(220/251)), ((267493/500000),(220/251)), ((214693/500000),(437411/500000)), ((6243/31250),(141537/250000)), ((147621/1000000),(115639/200000)), ((438497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(232313/500000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(232313/500000)⟩, ⟨1,0,false,(258123/500000)⟩, ⟨2,3,true,(267687/500000)⟩, ⟨3,6,false,(437411/500000)⟩, ⟨4,7,false,(141537/250000)⟩, ⟨5,7,true,(6243/31250)⟩, ⟨6,6,true,(214693/500000)⟩, ⟨7,9,true,(438497/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(258123/500000)), ((31/251),(470329/1000000)), ((267687/500000),(220/251)), ((535621/1000000),(220/251)), ((267687/500000),(220/251)), ((267687/500000),(220/251)), ((214693/500000),(852851/1000000)), ((6243/31250),(141537/250000)), ((80759/500000),(577793/1000000)), ((438497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(464379/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,8,true,(80759/500000)⟩, ⟨9,5,true,(267687/500000)⟩, ⟨10,4,true,(267687/500000)⟩, ⟨11,8,false,(577793/1000000)⟩, ⟨12,2,true,(267687/500000)⟩, ⟨0,11,false,(464379/1000000)⟩, ⟨2,3,true,(535621/1000000)⟩, ⟨3,6,false,(852851/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(258123/500000)), ((31/251),(470329/1000000)), ((535621/1000000),(220/251)), ((535779/1000000),(220/251)), ((535621/1000000),(220/251)), ((535621/1000000),(220/251)), ((110071/250000),(852851/1000000)), ((105337/500000),(141537/250000)), ((80759/500000),(577537/1000000)), ((438497/1000000),(156699/200000)), ((79179/100000),1), ((31/251),(464221/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨5,7,true,(105337/500000)⟩, ⟨6,6,true,(110071/250000)⟩, ⟨9,5,true,(535621/1000000)⟩, ⟨10,4,true,(535621/1000000)⟩, ⟨11,8,false,(577537/1000000)⟩, ⟨12,2,true,(535621/1000000)⟩, ⟨0,11,false,(464221/1000000)⟩, ⟨2,3,true,(535779/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,6,false,(852743/1000000)⟩, ⟨5,7,true,(210727/1000000)⟩, ⟨6,6,true,(440337/1000000)⟩, ⟨9,5,true,(535779/1000000)⟩, ⟨10,4,true,(535779/1000000)⟩, ⟨11,8,false,(288687/500000)⟩, ⟨12,2,true,(535779/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((5078152029799/125500000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-956089594607/62750000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-28061007840517/552200000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1386920521/20000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((42439397/3150050000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-18278625814933/251000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((16172718266237/251000000000000))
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
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((22395168127/250000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2583589174747/31375000000000))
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
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((8319/200000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1865918760541/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-952288610061/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,6,8) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht12 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨156, false, (43398848343/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (464221/1000000)⟩, ⟨358, false, (464221/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (164557305652909/251000000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26208455063/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (79988184347091/251000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (535779/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (10988896399/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,6) true (43398848343/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((43398848343/63001000000))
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
    cap_seed hs (4,5,1) true (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((464221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((464221/1000000))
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
    cap_seed hs (3,4,5) true (464221/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((464221/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (52012103601/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((52012103601/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52059629949/63001000000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cap_seed hs (0,4,5) true (164557305652909/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((164557305652909/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (19534883901/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((19534883901/40000000000))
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
    cap_seed hs (0,3,4) true (26208455063/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((26208455063/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (79988184347091/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-79988184347091/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (535779/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-535779/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (10988896399/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-10988896399/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(-1,[124, 178]), (1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(1,[16, 248]), (-1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 9 0 5 7 8
def clause : Clause := [[(-1,[57, 389]), (1,[578, 39]), (-1,[78, 359]), (-1,[58, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 6 0 2 5 8
def clause : Clause := [[(-1,[25, 468]), (1,[258, 46]), (-1,[58, 246]), (-1,[28, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 5 3 1 7 8
def clause : Clause := [[(1,[137, 58]), (-1,[178, 35]), (-1,[378, 15]), (-1,[138, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 5 2 1 7 8
def clause : Clause := [[(1,[127, 58]), (-1,[178, 25]), (-1,[278, 15]), (-1,[128, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 8 0 2 5 7
def clause : Clause := [[(-1,[25, 678]), (-1,[257, 68]), (-1,[57, 268]), (1,[27, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have h := p.upper_area.1
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 67, 59], ⟨578, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [77, 67, 75, 72, 20], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 2, [74, 61, 73, 69, 16], ⟨37, true, (180413/1000000)⟩⟩, ⟨.polynomial 3, [70, 61, 68, 62, 17], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [70, 37, 69, 38, 20], ⟨589, true, (55819/500000)⟩⟩, ⟨.polynomial 5, [54, 32, 49, 38, 8], ⟨359, true, (66039/500000)⟩⟩, ⟨.polynomial 6, [61, 29, 58, 37, 8], ⟨127, true, (100631/1000000)⟩⟩, ⟨.polynomial 7, [55, 30, 50, 38, 9], ⟨137, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (120173/1000000)⟩, ⟨127, true, (100631/1000000)⟩, ⟨359, true, (66039/500000)⟩, ⟨589, true, (55819/500000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨37, true, (180413/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨578, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [75, 58, 67, 61, 7], ⟨27, true, (102863/1000000)⟩⟩, ⟨.polynomial 9, [75, 34, 69, 37, 22], ⟨568, true, (125073/1000000)⟩⟩, ⟨.polynomial 10, [72, 5, 68, 37, 10], ⟨59, true, (21717/200000)⟩⟩, ⟨.polynomial 11, [50, 0, 48, 78, 49, 77, 30], ⟨789, true, (137803/1000000)⟩⟩, ⟨.polynomial 12, [37, 87, 72, 67, 75, 66, 22], ⟨16, true, (139389/1000000)⟩⟩, ⟨.polynomial 13, [80, 50, 72, 7, 79, 51, 30], ⟨578, true, (75857/500000)⟩⟩, ⟨.polynomial 14, [88, 44, 80, 68, 12, 49, 22], ⟨46, true, (30309/250000)⟩⟩, ⟨.polynomial 15, [81, 36, 10, 76, 4, 37, 27], ⟨567, true, (97003/1000000)⟩⟩]
def state1 : List Endpoint := [⟨567, true, (97003/1000000)⟩, ⟨46, true, (30309/250000)⟩, ⟨578, true, (75857/500000)⟩, ⟨16, true, (139389/1000000)⟩, ⟨789, true, (137803/1000000)⟩, ⟨59, true, (21717/200000)⟩, ⟨568, true, (125073/1000000)⟩, ⟨27, true, (102863/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [7, 83, 69], ⟨25, true, (288863/1000000)⟩⟩, ⟨.polynomial 17, [36, 14, 84], ⟨357, false, (301541/500000)⟩⟩, ⟨.polynomial 18, [32, 78, 8], ⟨56, false, (329211/500000)⟩⟩, ⟨.polynomial 19, [86, 33, 5], ⟨78, false, (631781/1000000)⟩⟩, ⟨.polynomial 20, [7, 80, 45], ⟨18, true, (325389/1000000)⟩⟩, ⟨.polynomial 21, [50, 7, 44], ⟨158, true, (168857/500000)⟩⟩, ⟨.polynomial 22, [61, 2], ⟨38, true, (13337/125000)⟩⟩, ⟨.polynomial 23, [62, 5], ⟨358, true, (114523/1000000)⟩⟩]
def state2 : List Endpoint := [⟨358, true, (114523/1000000)⟩, ⟨38, true, (13337/125000)⟩, ⟨158, true, (168857/500000)⟩, ⟨18, true, (325389/1000000)⟩, ⟨78, false, (631781/1000000)⟩, ⟨56, false, (329211/500000)⟩, ⟨357, false, (301541/500000)⟩, ⟨25, true, (288863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 25, [73], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [43, 64, 22, 23, 92, 2, 21], ⟨578, true, (4413/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [42, 57, 87, 12, 103, 84, 83], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 12, 89, 95, 90, 55, 52], ⟨179, true, (119271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, false⟩, [43, 2, 88, 96, 12, 27], ⟨27, true, (102903/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [44, 3, 89, 97, 44], ⟨78, false, (24279/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [45, 4, 90, 98, 20, 89], ⟨79, true, (541/5000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (541/5000)⟩, ⟨78, false, (24279/40000)⟩, ⟨27, true, (102903/1000000)⟩, ⟨179, true, (119271/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨578, true, (4413/25000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [46, 5, 91, 99, 52, 39, 77], ⟨347, false, (123357/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [47, 6, 92, 100, 52, 9], ⟨357, false, (492343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [48, 7, 93, 101, 52, 38], ⟨378, false, (214433/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [48, 60, 95, 22, 97, 47], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 4,5, false⟩, [49, 61, 96, 23, 106, 72, 70], ⟨456, true, (5987/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [50, 62, 97, 24, 103, 15], ⟨568, true, (1991/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 59, 6, 99, 108, 1, 71], ⟨457, true, (24827/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [3, 60, 7, 100, 105, 1, 34], ⟨578, true, (197787/1000000)⟩⟩]
def state4 : List Endpoint := [⟨578, true, (197787/1000000)⟩, ⟨457, true, (24827/200000)⟩, ⟨568, true, (1991/15625)⟩, ⟨456, true, (5987/50000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (214433/500000)⟩, ⟨357, false, (492343/1000000)⟩, ⟨347, false, (123357/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨578, true, (197787/1000000)⟩, ⟨457, true, (24827/200000)⟩, ⟨69, false, (1297/2000)⟩, ⟨378, false, (214433/500000)⟩, ⟨357, false, (492343/1000000)⟩, ⟨347, false, (123357/200000)⟩, ⟨78, false, (24279/40000)⟩, ⟨27, true, (102903/1000000)⟩, ⟨179, true, (119271/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨38, true, (13337/125000)⟩, ⟨18, true, (325389/1000000)⟩, ⟨25, true, (288863/1000000)⟩, ⟨789, true, (137803/1000000)⟩, ⟨59, true, (21717/200000)⟩, ⟨137, true, (120173/1000000)⟩, ⟨127, true, (100631/1000000)⟩, ⟨359, true, (66039/500000)⟩, ⟨578, false, (100899/200000)⟩, ⟨156, false, (43398848343/63001000000)⟩, ⟨148, false, (189/251)⟩, ⟨358, false, (464221/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26208455063/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (535779/1000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (535779/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10988896399/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 19, 23, 28, 29, 32, 33, 34, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 112, 113, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [6, 39, 68, 69, 76, 1, 49], ⟨456, true, (126269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [7, 40, 69, 70, 67, 16], ⟨689, true, (127447/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [31, 47, 63, 65, 16, 78, 74], ⟨56, true, (84717/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [32, 48, 64, 66, 81, 78, 16], ⟨16, true, (30391/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [33, 49, 65, 67, 11, 78, 71], ⟨67, true, (30151/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [34, 50, 66, 68, 67, 6, 5], ⟨567, true, (14019/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 50, 24, 68, 69, 5, 53], ⟨467, true, (23597/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 53, 24, 64, 87, 86, 85], ⟨27, true, (104163/1000000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (104163/1000000)⟩, ⟨467, true, (23597/200000)⟩, ⟨567, true, (14019/125000)⟩, ⟨67, true, (30151/250000)⟩, ⟨16, true, (30391/200000)⟩, ⟨56, true, (84717/250000)⟩, ⟨689, true, (127447/1000000)⟩, ⟨456, true, (126269/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 54, 25, 65, 19, 72], ⟨127, true, (103061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 55, 26, 66, 28, 57, 52], ⟨579, true, (48573/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [15, 3, 64, 68, 90, 89, 2], ⟨26, true, (1337/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [16, 4, 65, 69, 22, 75, 2], ⟨126, true, (100981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [17, 5, 66, 70, 71, 29], ⟨136, true, (61381/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [16, 52, 66, 67, 36, 33], ⟨568, false, (193181/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [35, 56, 8, 58, 28, 92, 3], ⟨27, true, (121327/1000000)⟩⟩, ⟨.polynomial 26, [0, 88, 77], ⟨25, true, (307327/1000000)⟩⟩]
def state6 : List Endpoint := [⟨25, true, (307327/1000000)⟩, ⟨27, true, (121327/1000000)⟩, ⟨568, false, (193181/500000)⟩, ⟨136, true, (61381/500000)⟩, ⟨126, true, (100981/500000)⟩, ⟨26, true, (1337/12500)⟩, ⟨579, true, (48573/500000)⟩, ⟨127, true, (103061/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 27, [90, 89, 17], ⟨45, true, (62027/200000)⟩⟩, ⟨.polynomial 0, [49, 90, 17], ⟨78, false, (146427/250000)⟩⟩, ⟨.polynomial 28, [14, 86, 59], ⟨18, true, (67591/200000)⟩⟩, ⟨.polynomial 29, [14, 87, 58], ⟨78, true, (76651/250000)⟩⟩, ⟨.polynomial 30, [29, 83, 78], ⟨234, true, (75493/250000)⟩⟩, ⟨.polynomial 31, [9, 82, 62], ⟨128, true, (193981/500000)⟩⟩, ⟨.polynomial 32, [80, 76, 15], ⟨347, true, (60797/200000)⟩⟩, ⟨.polynomial 33, [10, 76, 64], ⟨138, true, (154381/500000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (154381/500000)⟩, ⟨347, true, (60797/200000)⟩, ⟨128, true, (193981/500000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (67591/200000)⟩, ⟨78, false, (146427/250000)⟩, ⟨45, true, (62027/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [77, 76, 22], ⟨389, true, (313447/1000000)⟩⟩, ⟨.polynomial 35, [71, 18, 67], ⟨146, true, (60797/200000)⟩⟩, ⟨.polynomial 36, [70, 20, 68], ⟨156, true, (37269/125000)⟩⟩, ⟨.polynomial 37, [71, 27, 67], ⟨158, true, (383787/1000000)⟩⟩, ⟨.polynomial 38, [70, 36, 66], ⟨169, true, (305271/1000000)⟩⟩, ⟨.polynomial 39, [69, 37, 44], ⟨189, true, (175037/500000)⟩⟩, ⟨.polynomial 1, [110, 102, 14, 42, 66], ⟨28, true, (111047/1000000)⟩⟩, ⟨.polynomial 2, [108, 11, 43, 104, 63], ⟨37, true, (9937/50000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (9937/50000)⟩, ⟨28, true, (111047/1000000)⟩, ⟨189, true, (175037/500000)⟩, ⟨169, true, (305271/1000000)⟩, ⟨158, true, (383787/1000000)⟩, ⟨156, true, (37269/125000)⟩, ⟨146, true, (60797/200000)⟩, ⟨389, true, (313447/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 40, [104, 102, 48, 13, 63], ⟨15, true, (7219/62500)⟩⟩, ⟨.polynomial 3, [106, 99, 49, 13, 65], ⟨79, true, (5581/50000)⟩⟩, ⟨.polynomial 41, [17, 77, 1, 82, 44], ⟨59, true, (1617/12500)⟩⟩, ⟨.polynomial 5, [95, 78, 90, 83, 45], ⟨359, true, (20037/100000)⟩⟩, ⟨.polynomial 42, [85, 79, 84, 8, 46], ⟨589, true, (28981/200000)⟩⟩, ⟨.polynomial 43, [115, 96, 112, 48, 67], ⟨13, true, (81223/500000)⟩⟩, ⟨.polynomial 6, [102, 78, 16, 84, 60], ⟨127, true, (114089/1000000)⟩⟩, ⟨.polynomial 44, [36, 80, 107, 12, 25], ⟨16, true, (30667/200000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (30667/200000)⟩, ⟨127, true, (114089/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (28981/200000)⟩, ⟨359, true, (20037/100000)⟩, ⟨59, true, (1617/12500)⟩, ⟨79, true, (5581/50000)⟩, ⟨15, true, (7219/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (30667/200000)⟩, ⟨127, true, (114089/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨589, true, (28981/200000)⟩, ⟨359, true, (20037/100000)⟩, ⟨59, true, (1617/12500)⟩, ⟨79, true, (5581/50000)⟩, ⟨15, true, (7219/62500)⟩, ⟨37, true, (9937/50000)⟩, ⟨28, true, (111047/1000000)⟩, ⟨189, true, (175037/500000)⟩, ⟨169, true, (305271/1000000)⟩, ⟨146, true, (60797/200000)⟩, ⟨389, true, (313447/1000000)⟩, ⟨138, true, (154381/500000)⟩, ⟨347, true, (60797/200000)⟩, ⟨234, true, (75493/250000)⟩, ⟨78, true, (76651/250000)⟩, ⟨18, true, (67591/200000)⟩, ⟨78, false, (146427/250000)⟩, ⟨45, true, (62027/200000)⟩, ⟨25, true, (307327/1000000)⟩, ⟨27, true, (121327/1000000)⟩, ⟨579, true, (48573/500000)⟩, ⟨467, true, (23597/200000)⟩, ⟨567, true, (14019/125000)⟩, ⟨67, true, (30151/250000)⟩, ⟨456, true, (126269/1000000)⟩, ⟨578, true, (197787/1000000)⟩, ⟨69, false, (1297/2000)⟩, ⟨357, false, (492343/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨156, false, (43398848343/63001000000)⟩, ⟨358, false, (464221/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26208455063/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535779/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (10988896399/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 30, 33, 34, 35, 39, 40, 42, 44, 50, 51, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 117, 118, 119, 120] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 45, [75, 49, 72, 28, 19], ⟨568, true, (141599/1000000)⟩⟩, ⟨.polynomial 46, [51, 79, 60, 8, 15, 77, 43], ⟨137, true, (15797/125000)⟩⟩, ⟨.polynomial 11, [61, 7, 15, 78, 60, 77, 48], ⟨789, true, (148071/1000000)⟩⟩, ⟨.polynomial 14, [24, 57, 78, 71, 12, 30, 41], ⟨46, true, (64891/500000)⟩⟩, ⟨.polynomial 47, [22, 27, 14, 80, 77, 32, 45], ⟨157, true, (95587/1000000)⟩⟩, ⟨.polynomial 48, [21, 57, 74, 67, 37, 29, 41], ⟨267, true, (25289/200000)⟩⟩, ⟨.polynomial 18, [48, 78, 5], ⟨56, false, (80237/125000)⟩⟩, ⟨.polynomial 19, [83, 49, 24], ⟨578, false, (476891/1000000)⟩⟩]
def state10 : List Endpoint := [⟨578, false, (476891/1000000)⟩, ⟨56, false, (80237/125000)⟩, ⟨267, true, (25289/200000)⟩, ⟨157, true, (95587/1000000)⟩, ⟨46, true, (64891/500000)⟩, ⟨789, true, (148071/1000000)⟩, ⟨137, true, (15797/125000)⟩, ⟨568, true, (141599/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [8, 80, 59], ⟨18, true, (67867/200000)⟩⟩, ⟨.polynomial 49, [3, 75, 58], ⟨278, true, (62489/200000)⟩⟩, ⟨.polynomial 22, [69, 29], ⟨38, true, (119261/1000000)⟩⟩, ⟨.polynomial 23, [70, 41], ⟨358, true, (36181/250000)⟩⟩, ⟨.polynomial 24, [28], ⟨123, true, (75493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [57, 71, 19, 21, 88, 1, 16], ⟨578, true, (51407/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [57, 68, 86, 10, 95, 30, 84], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 40, 41, 91, 88, 68, 26], ⟨179, true, (61877/500000)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (61877/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨578, true, (51407/250000)⟩, ⟨123, true, (75493/250000)⟩, ⟨358, true, (36181/250000)⟩, ⟨38, true, (119261/1000000)⟩, ⟨278, true, (62489/200000)⟩, ⟨18, true, (67867/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [58, 2, 33, 92, 58], ⟨78, false, (577867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [59, 3, 34, 93, 22, 88], ⟨79, true, (118887/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [60, 4, 35, 94, 65, 55, 81], ⟨347, false, (605203/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [61, 5, 36, 95, 64, 53], ⟨378, false, (214053/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [49, 68, 2, 46, 40, 47, 76], ⟨457, true, (130237/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [50, 69, 3, 47, 96, 20, 24], ⟨578, true, (27679/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 71, 94, 48, 42, 1, 79], ⟨456, true, (133937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [6, 72, 95, 49, 94, 20], ⟨689, true, (847/6250)⟩⟩]
def state12 : List Endpoint := [⟨689, true, (847/6250)⟩, ⟨456, true, (133937/1000000)⟩, ⟨578, true, (27679/125000)⟩, ⟨457, true, (130237/1000000)⟩, ⟨378, false, (214053/500000)⟩, ⟨347, false, (605203/1000000)⟩, ⟨79, true, (118887/1000000)⟩, ⟨78, false, (577867/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [64, 78, 90, 92, 45, 44, 99], ⟨56, true, (362209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [65, 79, 91, 93, 47, 102, 42], ⟨67, true, (12709/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 80, 92, 94, 93, 5, 4], ⟨567, true, (14543/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 22, 28, 94, 95, 4, 39], ⟨467, true, (122397/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 83, 26, 43, 32, 84, 81], ⟨579, true, (13049/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [10, 1, 91, 93, 110, 109, 51], ⟨26, true, (21973/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [11, 2, 92, 94, 17, 99, 31], ⟨126, true, (108443/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [12, 3, 93, 95, 96, 29], ⟨136, true, (25213/200000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (25213/200000)⟩, ⟨126, true, (108443/500000)⟩, ⟨26, true, (21973/200000)⟩, ⟨579, true, (13049/125000)⟩, ⟨467, true, (122397/1000000)⟩, ⟨567, true, (14543/125000)⟩, ⟨67, true, (12709/100000)⟩, ⟨56, true, (362209/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨136, true, (25213/200000)⟩, ⟨126, true, (108443/500000)⟩, ⟨26, true, (21973/200000)⟩, ⟨579, true, (13049/125000)⟩, ⟨467, true, (122397/1000000)⟩, ⟨567, true, (14543/125000)⟩, ⟨67, true, (12709/100000)⟩, ⟨56, true, (362209/1000000)⟩, ⟨689, true, (847/6250)⟩, ⟨456, true, (133937/1000000)⟩, ⟨578, true, (27679/125000)⟩, ⟨457, true, (130237/1000000)⟩, ⟨378, false, (214053/500000)⟩, ⟨179, true, (61877/500000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨38, true, (119261/1000000)⟩, ⟨278, true, (62489/200000)⟩, ⟨18, true, (67867/200000)⟩, ⟨578, false, (476891/1000000)⟩, ⟨157, true, (95587/1000000)⟩, ⟨789, true, (148071/1000000)⟩, ⟨13, true, (81223/500000)⟩, ⟨59, true, (1617/12500)⟩, ⟨25, true, (307327/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨156, false, (43398848343/63001000000)⟩, ⟨358, false, (464221/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26208455063/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨35, true, (535779/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 22, 23, 24, 27, 29, 34, 37, 53, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [12, 41, 53, 54, 22, 66, 18], ⟨16, true, (80799/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [13, 42, 54, 55, 28, 20], ⟨568, false, (370541/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [28, 46, 7, 22, 26, 73, 4], ⟨27, true, (4971/40000)⟩⟩, ⟨.polynomial 26, [0, 71, 62], ⟨25, true, (12411/40000)⟩⟩, ⟨.polynomial 27, [73, 72, 15], ⟨45, true, (316237/1000000)⟩⟩, ⟨.polynomial 0, [40, 73, 15], ⟨78, false, (562063/1000000)⟩⟩, ⟨.polynomial 28, [5, 70, 49], ⟨18, true, (173799/500000)⟩⟩, ⟨.polynomial 29, [13, 71, 48], ⟨78, true, (31309/100000)⟩⟩]
def state14 : List Endpoint := [⟨78, true, (31309/100000)⟩, ⟨18, true, (173799/500000)⟩, ⟨78, false, (562063/1000000)⟩, ⟨45, true, (316237/1000000)⟩, ⟨25, true, (12411/40000)⟩, ⟨27, true, (4971/40000)⟩, ⟨568, false, (370541/1000000)⟩, ⟨16, true, (80799/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 30, [22, 68, 64], ⟨234, true, (304809/1000000)⟩⟩, ⟨.polynomial 31, [10, 67, 52], ⟨128, true, (201443/500000)⟩⟩, ⟨.polynomial 32, [66, 64, 14], ⟨347, true, (308397/1000000)⟩⟩, ⟨.polynomial 33, [11, 64, 54], ⟨138, true, (62413/200000)⟩⟩, ⟨.polynomial 34, [65, 64, 20], ⟨389, true, (4019/12500)⟩⟩, ⟨.polynomial 35, [60, 17, 57], ⟨146, true, (308397/1000000)⟩⟩, ⟨.polynomial 36, [34, 19, 58], ⟨156, true, (304931/1000000)⟩⟩, ⟨.polynomial 37, [35, 25, 57], ⟨158, true, (410019/1000000)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (410019/1000000)⟩, ⟨156, true, (304931/1000000)⟩, ⟨146, true, (308397/1000000)⟩, ⟨389, true, (4019/12500)⟩, ⟨138, true, (62413/200000)⟩, ⟨347, true, (308397/1000000)⟩, ⟨128, true, (201443/500000)⟩, ⟨234, true, (304809/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 38, [60, 29, 56], ⟨169, true, (154877/500000)⟩⟩, ⟨.polynomial 39, [59, 30, 38], ⟨189, true, (14593/40000)⟩⟩, ⟨.polynomial 1, [90, 85, 14, 34, 56], ⟨28, true, (57927/500000)⟩⟩, ⟨.polynomial 40, [86, 84, 42, 12, 53], ⟨15, true, (124937/1000000)⟩⟩, ⟨.polynomial 41, [15, 65, 0, 68, 45], ⟨59, true, (67041/500000)⟩⟩, ⟨.polynomial 42, [70, 66, 69, 5, 46], ⟨589, true, (76439/500000)⟩⟩, ⟨.polynomial 44, [29, 65, 86, 7, 20], ⟨16, true, (167441/1000000)⟩⟩, ⟨.polynomial 45, [90, 64, 87, 33, 17], ⟨568, true, (151469/1000000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (151469/1000000)⟩, ⟨16, true, (167441/1000000)⟩, ⟨589, true, (76439/500000)⟩, ⟨59, true, (67041/500000)⟩, ⟨15, true, (124937/1000000)⟩, ⟨28, true, (57927/500000)⟩, ⟨189, true, (14593/40000)⟩, ⟨169, true, (154877/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [88, 45, 87, 65, 18], ⟨689, true, (13933/100000)⟩⟩, ⟨.polynomial 51, [67, 21, 42, 5, 15, 93, 60], ⟨127, true, (60103/500000)⟩⟩, ⟨.polynomial 46, [68, 96, 77, 6, 14, 94, 61], ⟨137, true, (129729/1000000)⟩⟩, ⟨.polynomial 11, [78, 6, 14, 95, 77, 94, 65], ⟨789, true, (150431/1000000)⟩⟩, ⟨.polynomial 14, [24, 74, 95, 88, 9, 37, 59], ⟨46, true, (5277/40000)⟩⟩, ⟨.polynomial 47, [22, 32, 11, 97, 94, 39, 63], ⟨157, true, (25901/250000)⟩⟩, ⟨.polynomial 48, [21, 74, 91, 84, 45, 34, 59], ⟨267, true, (65679/500000)⟩⟩, ⟨.polynomial 52, [27, 72, 90, 95, 99, 89, 29], ⟨27, true, (124557/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (124557/1000000)⟩, ⟨267, true, (65679/500000)⟩, ⟨157, true, (25901/250000)⟩, ⟨46, true, (5277/40000)⟩, ⟨789, true, (150431/1000000)⟩, ⟨137, true, (129729/1000000)⟩, ⟨127, true, (60103/500000)⟩, ⟨689, true, (13933/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (124557/1000000)⟩, ⟨267, true, (65679/500000)⟩, ⟨157, true, (25901/250000)⟩, ⟨46, true, (5277/40000)⟩, ⟨789, true, (150431/1000000)⟩, ⟨137, true, (129729/1000000)⟩, ⟨127, true, (60103/500000)⟩, ⟨689, true, (13933/100000)⟩, ⟨568, true, (151469/1000000)⟩, ⟨16, true, (167441/1000000)⟩, ⟨589, true, (76439/500000)⟩, ⟨59, true, (67041/500000)⟩, ⟨169, true, (154877/500000)⟩, ⟨146, true, (308397/1000000)⟩, ⟨347, true, (308397/1000000)⟩, ⟨234, true, (304809/1000000)⟩, ⟨78, true, (31309/100000)⟩, ⟨78, false, (562063/1000000)⟩, ⟨45, true, (316237/1000000)⟩, ⟨579, true, (13049/125000)⟩, ⟨567, true, (14543/125000)⟩, ⟨67, true, (12709/100000)⟩, ⟨456, true, (133937/1000000)⟩, ⟨578, true, (27679/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (464221/1000000)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (26208455063/31500500000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 18, 21, 23, 24, 26, 27, 35, 37, 38, 41, 42, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 16, [0, 65, 57], ⟨25, true, (310557/1000000)⟩⟩, ⟨.polynomial 18, [34, 63, 9], ⟨56, false, (316013/500000)⟩⟩, ⟨.polynomial 19, [67, 35, 18], ⟨578, false, (94081/200000)⟩⟩, ⟨.polynomial 20, [12, 65, 44], ⟨18, true, (353441/1000000)⟩⟩, ⟨.polynomial 53, [66, 36, 11], ⟨69, false, (128833/200000)⟩⟩, ⟨.polynomial 49, [6, 61, 44], ⟨278, true, (158679/500000)⟩⟩, ⟨.polynomial 22, [55, 23], ⟨38, true, (12571/100000)⟩⟩, ⟨.polynomial 54, [21, 35], ⟨357, true, (168451/1000000)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (168451/1000000)⟩, ⟨38, true, (12571/100000)⟩, ⟨278, true, (158679/500000)⟩, ⟨69, false, (128833/200000)⟩, ⟨18, true, (353441/1000000)⟩, ⟨578, false, (94081/200000)⟩, ⟨56, false, (316013/500000)⟩, ⟨25, true, (310557/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 24, [23], ⟨123, true, (304809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [43, 53, 71, 12, 77, 24, 69], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 30, 31, 75, 73, 53, 22], ⟨179, true, (62447/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [44, 34, 27, 76, 22, 72], ⟨79, true, (121531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,4, true⟩, [45, 35, 28, 77, 49, 40, 65], ⟨347, false, (602481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [46, 36, 29, 78, 48, 38], ⟨378, false, (427927/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [9, 52, 2, 35, 32, 36, 60], ⟨457, true, (16619/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [10, 53, 3, 36, 79, 23, 25], ⟨578, true, (230073/1000000)⟩⟩]
def state19 : List Endpoint := [⟨578, true, (230073/1000000)⟩, ⟨457, true, (16619/125000)⟩, ⟨378, false, (427927/1000000)⟩, ⟨347, false, (602481/1000000)⟩, ⟨79, true, (121531/1000000)⟩, ⟨179, true, (62447/500000)⟩, ⟨236, true, (2979/25000)⟩, ⟨123, true, (304809/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [33, 55, 78, 37, 34, 1, 63], ⟨456, true, (136547/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [34, 56, 79, 38, 78, 21], ⟨689, true, (139721/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [49, 62, 74, 76, 17, 36, 82], ⟨56, true, (91347/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [50, 63, 75, 77, 19, 85, 35], ⟨67, true, (128459/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [51, 64, 76, 78, 77, 5, 4], ⟨567, true, (14743/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 23, 27, 78, 79, 4, 34], ⟨467, true, (15447/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [9, 0, 74, 76, 13, 81, 28], ⟨126, true, (111109/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 25, 28, 15, 91, 22, 90], ⟨27, true, (313/2500)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (313/2500)⟩, ⟨126, true, (111109/500000)⟩, ⟨467, true, (15447/125000)⟩, ⟨567, true, (14743/125000)⟩, ⟨67, true, (128459/1000000)⟩, ⟨56, true, (91347/250000)⟩, ⟨689, true, (139721/1000000)⟩, ⟨456, true, (136547/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 63, 75, 76, 49, 21], ⟨568, false, (36683/100000)⟩⟩, ⟨.polynomial 26, [1, 90, 82], ⟨25, true, (389/1250)⟩⟩, ⟨.polynomial 27, [92, 91, 11], ⟨45, true, (39869/125000)⟩⟩, ⟨.polynomial 0, [60, 92, 11], ⟨78, false, (276711/500000)⟩⟩, ⟨.polynomial 29, [8, 90, 67], ⟨78, true, (314459/1000000)⟩⟩, ⟨.polynomial 30, [19, 87, 83], ⟨234, true, (7629/25000)⟩⟩, ⟨.polynomial 31, [7, 86, 71], ⟨128, true, (204109/500000)⟩⟩, ⟨.polynomial 34, [82, 81, 13], ⟨389, true, (325721/1000000)⟩⟩]
def state21 : List Endpoint := [⟨389, true, (325721/1000000)⟩, ⟨128, true, (204109/500000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (314459/1000000)⟩, ⟨78, false, (276711/500000)⟩, ⟨45, true, (39869/125000)⟩, ⟨25, true, (389/1250)⟩, ⟨568, false, (36683/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨389, true, (325721/1000000)⟩, ⟨128, true, (204109/500000)⟩, ⟨234, true, (7629/25000)⟩, ⟨78, true, (314459/1000000)⟩, ⟨78, false, (276711/500000)⟩, ⟨45, true, (39869/125000)⟩, ⟨25, true, (389/1250)⟩, ⟨568, false, (36683/100000)⟩, ⟨467, true, (15447/125000)⟩, ⟨567, true, (14743/125000)⟩, ⟨67, true, (128459/1000000)⟩, ⟨56, true, (91347/250000)⟩, ⟨456, true, (136547/1000000)⟩, ⟨578, true, (230073/1000000)⟩, ⟨179, true, (62447/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨38, true, (12571/100000)⟩, ⟨278, true, (158679/500000)⟩, ⟨18, true, (353441/1000000)⟩, ⟨157, true, (25901/250000)⟩, ⟨789, true, (150431/1000000)⟩, ⟨59, true, (67041/500000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 21, 23, 25, 26, 28, 34, 36, 43, 51, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 35, [41, 8, 38], ⟨146, true, (38697/125000)⟩⟩, ⟨.polynomial 36, [20, 10, 39], ⟨156, true, (78637/250000)⟩⟩, ⟨.polynomial 37, [21, 15, 38], ⟨158, true, (426677/1000000)⟩⟩, ⟨.polynomial 38, [41, 17, 37], ⟨169, true, (155447/500000)⟩⟩, ⟨.polynomial 39, [40, 18, 24], ⟨189, true, (14733/40000)⟩⟩, ⟨.polynomial 1, [67, 64, 11, 21, 38], ⟨28, true, (11827/100000)⟩⟩, ⟨.polynomial 40, [65, 64, 27, 24, 35], ⟨15, true, (15963/125000)⟩⟩, ⟨.polynomial 41, [12, 46, 0, 49, 30], ⟨59, true, (33937/250000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (33937/250000)⟩, ⟨15, true, (15963/125000)⟩, ⟨28, true, (11827/100000)⟩, ⟨189, true, (14733/40000)⟩, ⟨169, true, (155447/500000)⟩, ⟨158, true, (426677/1000000)⟩, ⟨156, true, (78637/250000)⟩, ⟨146, true, (38697/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 42, [51, 47, 50, 5, 31], ⟨589, true, (157941/1000000)⟩⟩, ⟨.polynomial 44, [20, 46, 66, 7, 16], ⟨16, true, (172379/1000000)⟩⟩, ⟨.polynomial 45, [69, 45, 67, 23, 14], ⟨568, true, (77643/500000)⟩⟩, ⟨.polynomial 50, [68, 31, 67, 46, 15], ⟨689, true, (70951/500000)⟩⟩, ⟨.polynomial 51, [48, 18, 29, 5, 13, 72, 42], ⟨127, true, (30643/250000)⟩⟩, ⟨.polynomial 11, [58, 5, 13, 73, 57, 72, 46], ⟨789, true, (151407/1000000)⟩⟩, ⟨.polynomial 14, [20, 54, 73, 67, 8, 26, 40], ⟨46, true, (26559/200000)⟩⟩, ⟨.polynomial 47, [33, 37, 10, 75, 73, 28, 44], ⟨157, true, (26397/250000)⟩⟩]
def state23 : List Endpoint := [⟨157, true, (26397/250000)⟩, ⟨46, true, (26559/200000)⟩, ⟨789, true, (151407/1000000)⟩, ⟨127, true, (30643/250000)⟩, ⟨689, true, (70951/500000)⟩, ⟨568, true, (77643/500000)⟩, ⟨16, true, (172379/1000000)⟩, ⟨589, true, (157941/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 48, [18, 54, 70, 64, 31, 24, 41], ⟨267, true, (66101/500000)⟩⟩, ⟨.polynomial 52, [23, 52, 69, 74, 77, 68, 24], ⟨27, true, (126051/1000000)⟩⟩, ⟨.polynomial 16, [0, 78, 70], ⟨25, true, (312051/1000000)⟩⟩, ⟨.polynomial 18, [49, 76, 8], ⟨56, false, (628209/1000000)⟩⟩, ⟨.polynomial 19, [80, 50, 23], ⟨578, false, (117259/250000)⟩⟩, ⟨.polynomial 20, [11, 78, 58], ⟨18, true, (358379/1000000)⟩⟩, ⟨.polynomial 53, [79, 51, 10], ⟨69, false, (641593/1000000)⟩⟩, ⟨.polynomial 49, [6, 74, 58], ⟨278, true, (159101/500000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (159101/500000)⟩, ⟨69, false, (641593/1000000)⟩, ⟨18, true, (358379/1000000)⟩, ⟨578, false, (117259/250000)⟩, ⟨56, false, (628209/1000000)⟩, ⟨25, true, (312051/1000000)⟩, ⟨27, true, (126051/1000000)⟩, ⟨267, true, (66101/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [69, 28], ⟨38, true, (64033/500000)⟩⟩, ⟨.polynomial 24, [27], ⟨123, true, (7629/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [57, 66, 83, 11, 88, 28, 81], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 36, 37, 87, 85, 66, 23], ⟨179, true, (125257/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [58, 41, 31, 88, 20, 84], ⟨79, true, (61169/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [59, 42, 32, 89, 61, 53], ⟨378, false, (427889/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 64, 1, 40, 35, 42, 72], ⟨457, true, (26811/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 65, 2, 41, 90, 20, 22], ⟨578, true, (46781/200000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (46781/200000)⟩, ⟨457, true, (26811/200000)⟩, ⟨378, false, (427889/1000000)⟩, ⟨79, true, (61169/500000)⟩, ⟨179, true, (125257/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (64033/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨578, true, (46781/200000)⟩, ⟨457, true, (26811/200000)⟩, ⟨378, false, (427889/1000000)⟩, ⟨179, true, (125257/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨38, true, (64033/500000)⟩, ⟨278, true, (159101/500000)⟩, ⟨18, true, (358379/1000000)⟩, ⟨578, false, (117259/250000)⟩, ⟨25, true, (312051/1000000)⟩, ⟨27, true, (126051/1000000)⟩, ⟨157, true, (26397/250000)⟩, ⟨789, true, (151407/1000000)⟩, ⟨127, true, (30643/250000)⟩, ⟨59, true, (33937/250000)⟩, ⟨146, true, (38697/125000)⟩, ⟨128, true, (204109/500000)⟩, ⟨78, true, (314459/1000000)⟩, ⟨78, false, (276711/500000)⟩, ⟨45, true, (39869/125000)⟩, ⟨67, true, (128459/1000000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 18, 19, 24, 31, 33, 35, 36, 37, 42, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [19, 35, 57, 21, 20, 1, 43], ⟨456, true, (137869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [20, 36, 58, 22, 57, 14], ⟨689, true, (71033/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [30, 42, 53, 55, 12, 22, 61], ⟨56, true, (91711/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [31, 43, 54, 56, 14, 64, 21], ⟨67, true, (128863/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [32, 44, 55, 57, 56, 5, 4], ⟨567, true, (1483/12500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [32, 17, 19, 57, 58, 4, 21], ⟨467, true, (12403/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [8, 41, 53, 54, 11, 20, 23], ⟨126, true, (11217/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 42, 54, 55, 31, 16], ⟨568, false, (366047/1000000)⟩⟩]
def state26 : List Endpoint := [⟨568, false, (366047/1000000)⟩, ⟨126, true, (11217/50000)⟩, ⟨467, true, (12403/100000)⟩, ⟨567, true, (1483/12500)⟩, ⟨67, true, (128863/1000000)⟩, ⟨56, true, (91711/250000)⟩, ⟨689, true, (71033/500000)⟩, ⟨456, true, (137869/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [69, 68, 9], ⟨45, true, (64011/200000)⟩⟩, ⟨.polynomial 0, [39, 69, 9], ⟨78, false, (54959/100000)⟩⟩, ⟨.polynomial 29, [6, 67, 45], ⟨78, true, (314863/1000000)⟩⟩, ⟨.polynomial 30, [15, 64, 60], ⟨234, true, (305203/1000000)⟩⟩, ⟨.polynomial 31, [5, 63, 49], ⟨128, true, (20517/50000)⟩⟩, ⟨.polynomial 34, [60, 59, 11], ⟨389, true, (164033/500000)⟩⟩, ⟨.polynomial 35, [55, 8, 52], ⟨146, true, (31003/100000)⟩⟩, ⟨.polynomial 36, [27, 10, 53], ⟨156, true, (79307/250000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (79307/250000)⟩, ⟨146, true, (31003/100000)⟩, ⟨389, true, (164033/500000)⟩, ⟨128, true, (20517/50000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (314863/1000000)⟩, ⟨78, false, (54959/100000)⟩, ⟨45, true, (64011/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [28, 16, 52], ⟨158, true, (432493/1000000)⟩⟩, ⟨.polynomial 38, [55, 20, 51], ⟨169, true, (311257/1000000)⟩⟩, ⟨.polynomial 39, [54, 21, 31], ⟨189, true, (5776/15625)⟩⟩, ⟨.polynomial 1, [81, 78, 29, 25, 52], ⟨28, true, (11923/100000)⟩⟩, ⟨.polynomial 40, [79, 78, 35, 28, 49], ⟨15, true, (6457/50000)⟩⟩, ⟨.polynomial 41, [12, 60, 0, 63, 44], ⟨59, true, (3413/25000)⟩⟩, ⟨.polynomial 42, [65, 61, 64, 5, 45], ⟨589, true, (39927/250000)⟩⟩, ⟨.polynomial 44, [20, 60, 80, 7, 15], ⟨16, true, (173799/1000000)⟩⟩]
def state28 : List Endpoint := [⟨16, true, (173799/1000000)⟩, ⟨589, true, (39927/250000)⟩, ⟨59, true, (3413/25000)⟩, ⟨15, true, (6457/50000)⟩, ⟨28, true, (11923/100000)⟩, ⟨189, true, (5776/15625)⟩, ⟨169, true, (311257/1000000)⟩, ⟨158, true, (432493/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 45, [83, 59, 81, 24, 14], ⟨568, true, (157017/1000000)⟩⟩, ⟨.polynomial 50, [82, 38, 81, 60, 15], ⟨689, true, (143057/1000000)⟩⟩, ⟨.polynomial 51, [62, 36, 33, 5, 13, 86, 56], ⟨127, true, (123531/1000000)⟩⟩, ⟨.polynomial 11, [72, 5, 13, 87, 71, 86, 60], ⟨789, true, (75951/500000)⟩⟩, ⟨.polynomial 14, [38, 68, 87, 81, 8, 27, 54], ⟨46, true, (133241/1000000)⟩⟩, ⟨.polynomial 47, [37, 51, 10, 89, 87, 29, 58], ⟨157, true, (26681/250000)⟩⟩, ⟨.polynomial 48, [18, 68, 84, 78, 35, 24, 55], ⟨267, true, (66207/500000)⟩⟩, ⟨.polynomial 52, [41, 66, 83, 88, 91, 82, 23], ⟨27, true, (126537/1000000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (126537/1000000)⟩, ⟨267, true, (66207/500000)⟩, ⟨157, true, (26681/250000)⟩, ⟨46, true, (133241/1000000)⟩, ⟨789, true, (75951/500000)⟩, ⟨127, true, (123531/1000000)⟩, ⟨689, true, (143057/1000000)⟩, ⟨568, true, (157017/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨27, true, (126537/1000000)⟩, ⟨267, true, (66207/500000)⟩, ⟨157, true, (26681/250000)⟩, ⟨46, true, (133241/1000000)⟩, ⟨789, true, (75951/500000)⟩, ⟨127, true, (123531/1000000)⟩, ⟨689, true, (143057/1000000)⟩, ⟨568, true, (157017/1000000)⟩, ⟨16, true, (173799/1000000)⟩, ⟨589, true, (39927/250000)⟩, ⟨59, true, (3413/25000)⟩, ⟨169, true, (311257/1000000)⟩, ⟨146, true, (31003/100000)⟩, ⟨128, true, (20517/50000)⟩, ⟨234, true, (305203/1000000)⟩, ⟨78, true, (314863/1000000)⟩, ⟨78, false, (54959/100000)⟩, ⟨45, true, (64011/200000)⟩, ⟨567, true, (1483/12500)⟩, ⟨67, true, (128863/1000000)⟩, ⟨456, true, (137869/1000000)⟩, ⟨578, true, (46781/200000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 17, 19, 20, 21, 22, 23, 27, 28, 31, 32, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 16, [0, 60, 52], ⟨25, true, (312537/1000000)⟩⟩, ⟨.polynomial 18, [31, 58, 8], ⟨56, false, (313239/500000)⟩⟩, ⟨.polynomial 19, [62, 32, 17], ⟨578, false, (58579/125000)⟩⟩, ⟨.polynomial 20, [11, 60, 40], ⟨18, true, (359799/1000000)⟩⟩, ⟨.polynomial 53, [61, 33, 10], ⟨69, false, (320219/500000)⟩⟩, ⟨.polynomial 49, [6, 56, 40], ⟨278, true, (159207/500000)⟩⟩, ⟨.polynomial 22, [51, 22], ⟨38, true, (129111/1000000)⟩⟩, ⟨.polynomial 24, [21], ⟨123, true, (305203/1000000)⟩⟩]
def state30 : List Endpoint := [⟨123, true, (305203/1000000)⟩, ⟨38, true, (129111/1000000)⟩, ⟨278, true, (159207/500000)⟩, ⟨69, false, (320219/500000)⟩, ⟨18, true, (359799/1000000)⟩, ⟨578, false, (58579/125000)⟩, ⟨56, false, (313239/500000)⟩, ⟨25, true, (312537/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [39, 48, 65, 11, 70, 22, 63], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 27, 28, 69, 67, 48, 20], ⟨179, true, (627/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [40, 31, 25, 70, 20, 66], ⟨79, true, (61339/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [41, 32, 26, 71, 43, 35], ⟨378, false, (213939/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 46, 1, 31, 29, 32, 54], ⟨457, true, (67283/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [8, 47, 2, 32, 72, 20, 22], ⟨578, true, (47107/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [30, 49, 71, 33, 31, 1, 57], ⟨456, true, (27691/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [31, 50, 72, 34, 71, 19], ⟨689, true, (143141/1000000)⟩⟩]
def state31 : List Endpoint := [⟨689, true, (143141/1000000)⟩, ⟨456, true, (27691/200000)⟩, ⟨578, true, (47107/200000)⟩, ⟨457, true, (67283/500000)⟩, ⟨378, false, (213939/500000)⟩, ⟨79, true, (61339/500000)⟩, ⟨179, true, (627/5000)⟩, ⟨236, true, (14901/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [44, 56, 67, 69, 15, 33, 75], ⟨56, true, (91837/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [45, 57, 68, 70, 17, 78, 32], ⟨67, true, (32247/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 58, 69, 71, 70, 5, 4], ⟨567, true, (118941/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [46, 21, 24, 71, 72, 4, 31], ⟨467, true, (124221/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [8, 55, 67, 68, 12, 25, 33], ⟨126, true, (56339/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [9, 56, 68, 69, 45, 18], ⟨568, false, (45727/125000)⟩⟩, ⟨.polynomial 27, [83, 82, 9], ⟨45, true, (160283/500000)⟩⟩, ⟨.polynomial 0, [53, 83, 9], ⟨78, false, (13699/25000)⟩⟩]
def state32 : List Endpoint := [⟨78, false, (13699/25000)⟩, ⟨45, true, (160283/500000)⟩, ⟨568, false, (45727/125000)⟩, ⟨126, true, (56339/250000)⟩, ⟨467, true, (124221/1000000)⟩, ⟨567, true, (118941/1000000)⟩, ⟨67, true, (32247/250000)⟩, ⟨56, true, (91837/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 29, [6, 81, 59], ⟨78, true, (78747/250000)⟩⟩, ⟨.polynomial 30, [16, 78, 74], ⟨234, true, (38151/125000)⟩⟩, ⟨.polynomial 31, [5, 77, 63], ⟨128, true, (102839/250000)⟩⟩, ⟨.polynomial 34, [74, 73, 11], ⟨389, true, (329141/1000000)⟩⟩, ⟨.polynomial 35, [69, 8, 66], ⟨146, true, (310221/1000000)⟩⟩, ⟨.polynomial 36, [31, 10, 67], ⟨156, true, (63733/200000)⟩⟩, ⟨.polynomial 37, [32, 16, 66], ⟨158, true, (435259/1000000)⟩⟩, ⟨.polynomial 38, [69, 21, 65], ⟨169, true, (1557/5000)⟩⟩]
def state33 : List Endpoint := [⟨169, true, (1557/5000)⟩, ⟨158, true, (435259/1000000)⟩, ⟨156, true, (63733/200000)⟩, ⟨146, true, (310221/1000000)⟩, ⟨389, true, (329141/1000000)⟩, ⟨128, true, (102839/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (78747/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 39, [68, 22, 36], ⟨189, true, (185151/500000)⟩⟩, ⟨.polynomial 1, [95, 92, 32, 26, 66], ⟨28, true, (59837/500000)⟩⟩, ⟨.polynomial 40, [93, 92, 44, 30, 63], ⟨15, true, (129677/1000000)⟩⟩, ⟨.polynomial 3, [95, 91, 45, 10, 65], ⟨79, true, (61349/500000)⟩⟩, ⟨.polynomial 41, [13, 75, 1, 78, 59], ⟨59, true, (68419/500000)⟩⟩, ⟨.polynomial 42, [80, 76, 79, 6, 60], ⟨589, true, (160549/1000000)⟩⟩, ⟨.polynomial 44, [21, 75, 95, 8, 16], ⟨16, true, (87201/500000)⟩⟩, ⟨.polynomial 45, [98, 74, 96, 25, 15], ⟨568, true, (157761/1000000)⟩⟩]
def state34 : List Endpoint := [⟨568, true, (157761/1000000)⟩, ⟨16, true, (87201/500000)⟩, ⟨589, true, (160549/1000000)⟩, ⟨59, true, (68419/500000)⟩, ⟨79, true, (61349/500000)⟩, ⟨15, true, (129677/1000000)⟩, ⟨28, true, (59837/500000)⟩, ⟨189, true, (185151/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨568, true, (157761/1000000)⟩, ⟨16, true, (87201/500000)⟩, ⟨589, true, (160549/1000000)⟩, ⟨59, true, (68419/500000)⟩, ⟨79, true, (61349/500000)⟩, ⟨15, true, (129677/1000000)⟩, ⟨28, true, (59837/500000)⟩, ⟨189, true, (185151/500000)⟩, ⟨169, true, (1557/5000)⟩, ⟨146, true, (310221/1000000)⟩, ⟨389, true, (329141/1000000)⟩, ⟨128, true, (102839/250000)⟩, ⟨234, true, (38151/125000)⟩, ⟨78, true, (78747/250000)⟩, ⟨78, false, (13699/25000)⟩, ⟨45, true, (160283/500000)⟩, ⟨568, false, (45727/125000)⟩, ⟨467, true, (124221/1000000)⟩, ⟨567, true, (118941/1000000)⟩, ⟨67, true, (32247/250000)⟩, ⟨456, true, (27691/200000)⟩, ⟨578, true, (47107/200000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨278, true, (159207/500000)⟩, ⟨18, true, (359799/1000000)⟩, ⟨25, true, (312537/1000000)⟩, ⟨789, true, (75951/500000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨258, false, (52012103601/63001000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 26, 32, 34, 36, 39, 44, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 50, [62, 26, 61, 40, 14], ⟨689, true, (71783/500000)⟩⟩, ⟨.polynomial 51, [42, 26, 24, 6, 12, 66, 36], ⟨127, true, (123917/1000000)⟩⟩, ⟨.polynomial 11, [52, 5, 12, 67, 51, 66, 40], ⟨789, true, (152117/1000000)⟩⟩, ⟨.polynomial 14, [28, 48, 67, 61, 9, 23, 34], ⟨46, true, (26691/200000)⟩⟩, ⟨.polynomial 47, [28, 31, 11, 69, 67, 25, 38], ⟨157, true, (53567/500000)⟩⟩, ⟨.polynomial 48, [17, 48, 64, 58, 27, 22, 35], ⟨267, true, (132487/1000000)⟩⟩, ⟨.polynomial 52, [31, 46, 63, 68, 71, 62, 22], ⟨27, true, (126741/1000000)⟩⟩, ⟨.polynomial 16, [0, 72, 64], ⟨25, true, (312741/1000000)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (312741/1000000)⟩, ⟨27, true, (126741/1000000)⟩, ⟨267, true, (132487/1000000)⟩, ⟨157, true, (53567/500000)⟩, ⟨46, true, (26691/200000)⟩, ⟨789, true, (152117/1000000)⟩, ⟨127, true, (123917/1000000)⟩, ⟨689, true, (71783/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [43, 70, 8], ⟨56, false, (312867/500000)⟩⟩, ⟨.polynomial 19, [74, 44, 22], ⟨578, false, (468507/1000000)⟩⟩, ⟨.polynomial 20, [11, 72, 52], ⟨18, true, (180201/500000)⟩⟩, ⟨.polynomial 55, [30, 15, 50], ⟨69, true, (172343/500000)⟩⟩, ⟨.polynomial 53, [74, 46, 11], ⟨69, false, (639929/1000000)⟩⟩, ⟨.polynomial 49, [7, 69, 53], ⟨278, true, (318487/1000000)⟩⟩, ⟨.polynomial 24, [26], ⟨123, true, (38151/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 60, 77, 11, 82, 27, 75], ⟨236, true, (119209/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (119209/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨278, true, (318487/1000000)⟩, ⟨69, false, (639929/1000000)⟩, ⟨69, true, (172343/500000)⟩, ⟨18, true, (180201/500000)⟩, ⟨578, false, (468507/1000000)⟩, ⟨56, false, (312867/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 34, 35, 81, 79, 60, 24], ⟨179, true, (125459/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [52, 38, 30, 82, 20, 78], ⟨79, true, (30703/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [53, 39, 31, 83, 55, 47], ⟨378, false, (3423/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [6, 58, 1, 38, 34, 39, 66], ⟨457, true, (26959/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [7, 59, 2, 39, 84, 20, 22], ⟨578, true, (236253/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [35, 61, 83, 40, 36, 1, 69], ⟨456, true, (34679/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [36, 62, 84, 41, 83, 19], ⟨689, true, (143603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [57, 0, 11, 85, 58, 26], ⟨56, false, (156343/250000)⟩⟩]
def state37 : List Endpoint := [⟨56, false, (156343/250000)⟩, ⟨689, true, (143603/1000000)⟩, ⟨456, true, (34679/250000)⟩, ⟨578, true, (236253/1000000)⟩, ⟨457, true, (26959/200000)⟩, ⟨378, false, (3423/8000)⟩, ⟨79, true, (30703/250000)⟩, ⟨179, true, (125459/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨56, false, (156343/250000)⟩, ⟨689, true, (143603/1000000)⟩, ⟨456, true, (34679/250000)⟩, ⟨578, true, (236253/1000000)⟩, ⟨457, true, (26959/200000)⟩, ⟨378, false, (3423/8000)⟩, ⟨179, true, (125459/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨278, true, (318487/1000000)⟩, ⟨18, true, (180201/500000)⟩, ⟨578, false, (468507/1000000)⟩, ⟨25, true, (312741/1000000)⟩, ⟨27, true, (126741/1000000)⟩, ⟨157, true, (53567/500000)⟩, ⟨789, true, (152117/1000000)⟩, ⟨127, true, (123917/1000000)⟩, ⟨59, true, (68419/500000)⟩, ⟨146, true, (310221/1000000)⟩, ⟨128, true, (102839/250000)⟩, ⟨78, true, (78747/250000)⟩, ⟨45, true, (160283/500000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14, 16, 17, 19, 21, 22, 27, 33, 35, 37, 39, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [27, 38, 49, 51, 12, 21, 56], ⟨56, true, (367567/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [28, 39, 50, 52, 14, 59, 21], ⟨67, true, (25807/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [29, 40, 51, 53, 52, 6, 5], ⟨567, true, (4763/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [29, 17, 19, 53, 54, 5, 21], ⟨467, true, (62151/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [9, 37, 49, 50, 12, 20, 23], ⟨126, true, (56449/250000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 38, 50, 51, 29, 16], ⟨568, false, (22859/62500)⟩⟩, ⟨.polynomial 27, [64, 63, 10], ⟨45, true, (64159/200000)⟩⟩, ⟨.polynomial 0, [36, 64, 10], ⟨78, false, (273621/500000)⟩⟩]
def state38 : List Endpoint := [⟨78, false, (273621/500000)⟩, ⟨45, true, (64159/200000)⟩, ⟨568, false, (22859/62500)⟩, ⟨126, true, (56449/250000)⟩, ⟨467, true, (62151/500000)⟩, ⟨567, true, (4763/40000)⟩, ⟨67, true, (25807/200000)⟩, ⟨56, true, (367567/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 29, [6, 62, 41], ⟨78, true, (63007/200000)⟩⟩, ⟨.polynomial 30, [16, 60, 56], ⟨234, true, (305209/1000000)⟩⟩, ⟨.polynomial 31, [5, 59, 45], ⟨128, true, (102949/250000)⟩⟩, ⟨.polynomial 34, [56, 55, 12], ⟨389, true, (329603/1000000)⟩⟩, ⟨.polynomial 35, [51, 8, 48], ⟨146, true, (155151/500000)⟩⟩, ⟨.polynomial 36, [27, 10, 49], ⟨156, true, (319209/1000000)⟩⟩, ⟨.polynomial 37, [28, 17, 48], ⟨158, true, (436387/1000000)⟩⟩, ⟨.polynomial 38, [51, 21, 47], ⟨169, true, (311459/1000000)⟩⟩]
def state39 : List Endpoint := [⟨169, true, (311459/1000000)⟩, ⟨158, true, (436387/1000000)⟩, ⟨156, true, (319209/1000000)⟩, ⟨146, true, (155151/500000)⟩, ⟨389, true, (329603/1000000)⟩, ⟨128, true, (102949/250000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (63007/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 39, [50, 22, 31], ⟨189, true, (23161/62500)⟩⟩, ⟨.polynomial 40, [73, 72, 34, 27, 45], ⟨15, true, (64951/500000)⟩⟩, ⟨.polynomial 3, [75, 71, 35, 9, 47], ⟨79, true, (122819/1000000)⟩⟩, ⟨.polynomial 41, [12, 56, 1, 59, 42], ⟨59, true, (8561/62500)⟩⟩, ⟨.polynomial 42, [61, 57, 60, 5, 43], ⟨589, true, (40223/250000)⟩⟩, ⟨.polynomial 44, [20, 56, 75, 7, 15], ⟨16, true, (17463/100000)⟩⟩, ⟨.polynomial 45, [78, 55, 76, 25, 14], ⟨568, true, (15809/100000)⟩⟩, ⟨.polynomial 50, [77, 38, 76, 56, 15], ⟨689, true, (143791/1000000)⟩⟩]
def state40 : List Endpoint := [⟨689, true, (143791/1000000)⟩, ⟨568, true, (15809/100000)⟩, ⟨16, true, (17463/100000)⟩, ⟨589, true, (40223/250000)⟩, ⟨59, true, (8561/62500)⟩, ⟨79, true, (122819/1000000)⟩, ⟨15, true, (64951/500000)⟩, ⟨189, true, (23161/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [58, 36, 33, 6, 13, 81, 53], ⟨127, true, (62039/500000)⟩⟩, ⟨.polynomial 11, [68, 5, 13, 82, 67, 81, 56], ⟨789, true, (15221/100000)⟩⟩, ⟨.polynomial 47, [36, 48, 9, 83, 81, 29, 54], ⟨157, true, (107311/1000000)⟩⟩, ⟨.polynomial 48, [17, 63, 79, 73, 35, 23, 52], ⟨267, true, (33129/250000)⟩⟩, ⟨.polynomial 52, [40, 61, 78, 82, 85, 77, 22], ⟨27, true, (126817/1000000)⟩⟩, ⟨.polynomial 16, [0, 86, 79], ⟨25, true, (312817/1000000)⟩⟩, ⟨.polynomial 19, [87, 59, 21], ⟨578, false, (23423/50000)⟩⟩, ⟨.polynomial 20, [9, 85, 66], ⟨18, true, (36063/100000)⟩⟩]
def state41 : List Endpoint := [⟨18, true, (36063/100000)⟩, ⟨578, false, (23423/50000)⟩, ⟨25, true, (312817/1000000)⟩, ⟨27, true, (126817/1000000)⟩, ⟨267, true, (33129/250000)⟩, ⟨157, true, (107311/1000000)⟩, ⟨789, true, (15221/100000)⟩, ⟨127, true, (62039/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [30, 13, 64], ⟨69, true, (172427/500000)⟩⟩, ⟨.polynomial 53, [87, 61, 9], ⟨69, false, (79963/125000)⟩⟩, ⟨.polynomial 49, [6, 83, 67], ⟨278, true, (79629/250000)⟩⟩, ⟨.polynomial 24, [25], ⟨123, true, (305209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [36, 33, 34, 93, 91, 73, 20], ⟨179, true, (125487/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [66, 40, 28, 94, 17, 90], ⟨79, true, (122869/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [67, 41, 29, 95, 68, 62], ⟨378, false, (213937/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [5, 71, 1, 37, 32, 41, 79], ⟨457, true, (134897/1000000)⟩⟩]
def state42 : List Endpoint := [⟨457, true, (134897/1000000)⟩, ⟨378, false, (213937/500000)⟩, ⟨79, true, (122869/1000000)⟩, ⟨179, true, (125487/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨278, true, (79629/250000)⟩, ⟨69, false, (79963/125000)⟩, ⟨69, true, (172427/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨457, true, (134897/1000000)⟩, ⟨378, false, (213937/500000)⟩, ⟨79, true, (122869/1000000)⟩, ⟨179, true, (125487/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨278, true, (79629/250000)⟩, ⟨69, false, (79963/125000)⟩, ⟨69, true, (172427/500000)⟩, ⟨18, true, (36063/100000)⟩, ⟨578, false, (23423/50000)⟩, ⟨25, true, (312817/1000000)⟩, ⟨27, true, (126817/1000000)⟩, ⟨157, true, (107311/1000000)⟩, ⟨789, true, (15221/100000)⟩, ⟨127, true, (62039/500000)⟩, ⟨568, true, (15809/100000)⟩, ⟨589, true, (40223/250000)⟩, ⟨59, true, (8561/62500)⟩, ⟨146, true, (155151/500000)⟩, ⟨128, true, (102949/250000)⟩, ⟨234, true, (305209/1000000)⟩, ⟨78, true, (63007/200000)⟩, ⟨78, false, (273621/500000)⟩, ⟨45, true, (64159/200000)⟩, ⟨67, true, (25807/200000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (535779/1000000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 19, 20, 27, 29, 30, 31, 32, 33, 38, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [6, 35, 2, 24, 59, 15, 16], ⟨578, true, (47313/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [23, 37, 58, 25, 24, 1, 45], ⟨456, true, (8677/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [24, 38, 59, 26, 58, 15], ⟨689, true, (143807/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [34, 0, 10, 60, 35, 20], ⟨56, false, (312577/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [34, 45, 56, 58, 14, 27, 63], ⟨56, true, (183827/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [35, 46, 57, 59, 16, 66, 26], ⟨67, true, (32263/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [36, 47, 58, 60, 59, 6, 5], ⟨567, true, (119133/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [36, 19, 21, 60, 61, 5, 25], ⟨467, true, (62169/500000)⟩⟩]
def state43 : List Endpoint := [⟨467, true, (62169/500000)⟩, ⟨567, true, (119133/1000000)⟩, ⟨67, true, (32263/250000)⟩, ⟨56, true, (183827/500000)⟩, ⟨56, false, (312577/500000)⟩, ⟨689, true, (143807/1000000)⟩, ⟨456, true, (8677/62500)⟩, ⟨578, true, (47313/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [9, 44, 56, 57, 12, 22, 27], ⟨126, true, (3531/15625)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [10, 45, 57, 58, 36, 18], ⟨568, false, (182859/500000)⟩⟩, ⟨.polynomial 27, [71, 70, 10], ⟨45, true, (320897/1000000)⟩⟩, ⟨.polynomial 0, [43, 71, 10], ⟨78, false, (54693/100000)⟩⟩, ⟨.polynomial 29, [6, 69, 48], ⟨78, true, (78763/250000)⟩⟩, ⟨.polynomial 31, [4, 65, 51], ⟨128, true, (25749/62500)⟩⟩, ⟨.polynomial 34, [62, 61, 11], ⟨389, true, (329807/1000000)⟩⟩, ⟨.polynomial 35, [57, 7, 54], ⟨146, true, (155169/500000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (155169/500000)⟩, ⟨389, true, (329807/1000000)⟩, ⟨128, true, (25749/62500)⟩, ⟨78, true, (78763/250000)⟩, ⟨78, false, (54693/100000)⟩, ⟨45, true, (320897/1000000)⟩, ⟨568, false, (182859/500000)⟩, ⟨126, true, (3531/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 36, [28, 9, 55], ⟨156, true, (79861/250000)⟩⟩, ⟨.polynomial 37, [29, 16, 54], ⟨158, true, (109219/250000)⟩⟩, ⟨.polynomial 38, [57, 21, 53], ⟨169, true, (311487/1000000)⟩⟩, ⟨.polynomial 39, [56, 22, 32], ⟨189, true, (370697/1000000)⟩⟩, ⟨.polynomial 40, [79, 78, 37, 28, 51], ⟨15, true, (64997/500000)⟩⟩, ⟨.polynomial 41, [10, 61, 0, 64, 47], ⟨59, true, (27407/200000)⟩⟩, ⟨.polynomial 42, [66, 62, 65, 4, 48], ⟨589, true, (2013/12500)⟩⟩, ⟨.polynomial 44, [18, 61, 80, 6, 13], ⟨16, true, (6989/40000)⟩⟩]
def state45 : List Endpoint := [⟨16, true, (6989/40000)⟩, ⟨589, true, (2013/12500)⟩, ⟨59, true, (27407/200000)⟩, ⟨15, true, (64997/500000)⟩, ⟨189, true, (370697/1000000)⟩, ⟨169, true, (311487/1000000)⟩, ⟨158, true, (109219/250000)⟩, ⟨156, true, (79861/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 45, [83, 60, 81, 23, 12], ⟨568, true, (158233/1000000)⟩⟩, ⟨.polynomial 50, [82, 38, 81, 61, 13], ⟨689, true, (143889/1000000)⟩⟩, ⟨.polynomial 51, [63, 36, 31, 5, 12, 86, 58], ⟨127, true, (7759/62500)⟩⟩, ⟨.polynomial 11, [73, 5, 12, 87, 72, 86, 61], ⟨789, true, (609/4000)⟩⟩, ⟨.polynomial 47, [36, 53, 8, 88, 86, 27, 59], ⟨157, true, (13423/125000)⟩⟩, ⟨.polynomial 48, [49, 68, 84, 78, 33, 21, 57], ⟨267, true, (132529/1000000)⟩⟩, ⟨.polynomial 52, [40, 66, 83, 87, 90, 82, 20], ⟨27, true, (63423/500000)⟩⟩, ⟨.polynomial 16, [0, 91, 84], ⟨25, true, (156423/500000)⟩⟩]
def state46 : List Endpoint := [⟨25, true, (156423/500000)⟩, ⟨27, true, (63423/500000)⟩, ⟨267, true, (132529/1000000)⟩, ⟨157, true, (13423/125000)⟩, ⟨789, true, (609/4000)⟩, ⟨127, true, (7759/62500)⟩, ⟨689, true, (143889/1000000)⟩, ⟨568, true, (158233/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨25, true, (156423/500000)⟩, ⟨27, true, (63423/500000)⟩, ⟨267, true, (132529/1000000)⟩, ⟨157, true, (13423/125000)⟩, ⟨789, true, (609/4000)⟩, ⟨127, true, (7759/62500)⟩, ⟨689, true, (143889/1000000)⟩, ⟨568, true, (158233/1000000)⟩, ⟨16, true, (6989/40000)⟩, ⟨589, true, (2013/12500)⟩, ⟨59, true, (27407/200000)⟩, ⟨169, true, (311487/1000000)⟩, ⟨146, true, (155169/500000)⟩, ⟨128, true, (25749/62500)⟩, ⟨78, true, (78763/250000)⟩, ⟨78, false, (54693/100000)⟩, ⟨45, true, (320897/1000000)⟩, ⟨567, true, (119133/1000000)⟩, ⟨67, true, (32263/250000)⟩, ⟨56, false, (312577/500000)⟩, ⟨456, true, (8677/62500)⟩, ⟨578, true, (47313/200000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨579, true, (13049/125000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨38, false, (19534883901/40000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 18, 19, 20, 21, 25, 26, 28, 30, 31, 36, 57, 58, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 19, [52, 29, 14], ⟨578, false, (468443/1000000)⟩⟩, ⟨.polynomial 20, [9, 50, 35], ⟨18, true, (14429/40000)⟩⟩, ⟨.polynomial 53, [51, 30, 8], ⟨69, false, (319803/500000)⟩⟩, ⟨.polynomial 49, [5, 48, 35], ⟨278, true, (318529/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [23, 21, 22, 56, 54, 40, 15], ⟨179, true, (62751/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [34, 26, 19, 57, 15, 53], ⟨79, true, (122893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [35, 27, 20, 58, 36, 31], ⟨378, false, (427873/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [4, 38, 1, 25, 23, 27, 46], ⟨457, true, (67471/500000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (67471/500000)⟩, ⟨378, false, (427873/1000000)⟩, ⟨79, true, (122893/1000000)⟩, ⟨179, true, (62751/500000)⟩, ⟨278, true, (318529/1000000)⟩, ⟨69, false, (319803/500000)⟩, ⟨18, true, (14429/40000)⟩, ⟨578, false, (468443/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [5, 39, 2, 26, 59, 15, 17], ⟨578, true, (2367/10000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [24, 41, 58, 27, 25, 1, 49], ⟨456, true, (138883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [37, 47, 55, 57, 10, 26, 61], ⟨56, true, (367689/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [38, 48, 56, 58, 12, 64, 25], ⟨67, true, (64529/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [39, 49, 57, 59, 58, 4, 3], ⟨567, true, (119159/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 16, 18, 59, 60, 3, 25], ⟨467, true, (124353/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [7, 46, 55, 56, 36, 19, 27], ⟨126, true, (113031/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [8, 47, 56, 57, 40, 14], ⟨568, false, (91427/250000)⟩⟩]
def state48 : List Endpoint := [⟨568, false, (91427/250000)⟩, ⟨126, true, (113031/500000)⟩, ⟨467, true, (124353/1000000)⟩, ⟨567, true, (119159/1000000)⟩, ⟨67, true, (64529/500000)⟩, ⟨56, true, (367689/1000000)⟩, ⟨456, true, (138883/1000000)⟩, ⟨578, true, (2367/10000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 27, [69, 68, 8], ⟨45, true, (160471/500000)⟩⟩, ⟨.polynomial 0, [46, 69, 8], ⟨78, false, (109359/200000)⟩⟩, ⟨.polynomial 29, [6, 67, 50], ⟨78, true, (157529/500000)⟩⟩, ⟨.polynomial 31, [4, 64, 53], ⟨128, true, (206031/500000)⟩⟩, ⟨.polynomial 35, [58, 6, 55], ⟨146, true, (310353/1000000)⟩⟩, ⟨.polynomial 36, [24, 8, 56], ⟨156, true, (319543/1000000)⟩⟩, ⟨.polynomial 37, [25, 13, 55], ⟨158, true, (109271/250000)⟩⟩, ⟨.polynomial 39, [56, 18, 27], ⟨189, true, (5793/15625)⟩⟩]
def state49 : List Endpoint := [⟨189, true, (5793/15625)⟩, ⟨158, true, (109271/250000)⟩, ⟨156, true, (319543/1000000)⟩, ⟨146, true, (310353/1000000)⟩, ⟨128, true, (206031/500000)⟩, ⟨78, true, (157529/500000)⟩, ⟨78, false, (109359/200000)⟩, ⟨45, true, (160471/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 40, [75, 74, 34, 22, 52], ⟨15, true, (130033/1000000)⟩⟩, ⟨.polynomial 41, [8, 61, 0, 64, 49], ⟨59, true, (137061/1000000)⟩⟩, ⟨.polynomial 42, [66, 62, 65, 3, 50], ⟨589, true, (161103/1000000)⟩⟩, ⟨.polynomial 44, [16, 61, 76, 5, 11], ⟨16, true, (174763/1000000)⟩⟩, ⟨.polynomial 45, [79, 60, 77, 19, 10], ⟨568, true, (31659/200000)⟩⟩, ⟨.polynomial 50, [78, 33, 77, 61, 11], ⟨689, true, (143931/1000000)⟩⟩, ⟨.polynomial 51, [63, 30, 26, 5, 10, 82, 59], ⟨127, true, (124171/1000000)⟩⟩, ⟨.polynomial 47, [29, 54, 7, 83, 81, 22, 59], ⟨157, true, (13427/125000)⟩⟩]
def state50 : List Endpoint := [⟨157, true, (13427/125000)⟩, ⟨127, true, (124171/1000000)⟩, ⟨689, true, (143931/1000000)⟩, ⟨568, true, (31659/200000)⟩, ⟨16, true, (174763/1000000)⟩, ⟨589, true, (161103/1000000)⟩, ⟨59, true, (137061/1000000)⟩, ⟨15, true, (130033/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨157, true, (13427/125000)⟩, ⟨127, true, (124171/1000000)⟩, ⟨689, true, (143931/1000000)⟩, ⟨568, true, (31659/200000)⟩, ⟨16, true, (174763/1000000)⟩, ⟨589, true, (161103/1000000)⟩, ⟨59, true, (137061/1000000)⟩, ⟨146, true, (310353/1000000)⟩, ⟨78, true, (157529/500000)⟩, ⟨78, false, (109359/200000)⟩, ⟨45, true, (160471/500000)⟩, ⟨568, false, (91427/250000)⟩, ⟨67, true, (64529/500000)⟩, ⟨456, true, (138883/1000000)⟩, ⟨578, true, (2367/10000)⟩, ⟨378, false, (427873/1000000)⟩, ⟨25, true, (156423/500000)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (464221/1000000)⟩, ⟨125, false, (52059629949/63001000000)⟩, ⟨248, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 11, 13, 14, 15, 16, 20, 22, 23, 25, 32, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [16, 24, 37, 40, 43, 36, 11], ⟨27, true, (126857/1000000)⟩⟩, ⟨.polynomial 16, [0, 44, 38], ⟨25, true, (312857/1000000)⟩⟩, ⟨.polynomial 19, [45, 24, 10], ⟨578, false, (468437/1000000)⟩⟩, ⟨.polynomial 20, [7, 43, 28], ⟨18, true, (360763/1000000)⟩⟩, ⟨.polynomial 53, [44, 25, 6], ⟨69, false, (159891/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [27, 19, 13, 48, 11, 44], ⟨79, true, (122903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 29, 0, 18, 16, 19, 36], ⟨457, true, (67481/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [2, 30, 1, 19, 49, 10, 12], ⟨578, true, (236759/1000000)⟩⟩]
def state51 : List Endpoint := [⟨578, true, (236759/1000000)⟩, ⟨457, true, (67481/500000)⟩, ⟨79, true, (122903/1000000)⟩, ⟨69, false, (159891/250000)⟩, ⟨18, true, (360763/1000000)⟩, ⟨578, false, (468437/1000000)⟩, ⟨25, true, (312857/1000000)⟩, ⟨27, true, (126857/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [17, 32, 48, 20, 18, 1, 39], ⟨456, true, (27781/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [29, 37, 45, 47, 7, 19, 51], ⟨56, true, (367703/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [30, 38, 46, 48, 9, 54, 18], ⟨67, true, (129061/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [31, 39, 47, 49, 48, 4, 3], ⟨567, true, (11917/100000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [31, 12, 13, 49, 50, 3, 19], ⟨467, true, (3109/25000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 5,8, false⟩, [28, 37, 45, 46, 31, 10], ⟨568, false, (45713/125000)⟩⟩, ⟨.polynomial 27, [58, 57, 7], ⟨45, true, (160481/500000)⟩⟩, ⟨.polynomial 29, [4, 55, 39], ⟨78, true, (315061/1000000)⟩⟩]
def state52 : List Endpoint := [⟨78, true, (315061/1000000)⟩, ⟨45, true, (160481/500000)⟩, ⟨568, false, (45713/125000)⟩, ⟨467, true, (3109/25000)⟩, ⟨567, true, (11917/100000)⟩, ⟨67, true, (129061/1000000)⟩, ⟨56, true, (367703/1000000)⟩, ⟨456, true, (27781/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨78, true, (315061/1000000)⟩, ⟨45, true, (160481/500000)⟩, ⟨568, false, (45713/125000)⟩, ⟨467, true, (3109/25000)⟩, ⟨567, true, (11917/100000)⟩, ⟨56, true, (367703/1000000)⟩, ⟨578, true, (236759/1000000)⟩, ⟨18, true, (360763/1000000)⟩, ⟨157, true, (13427/125000)⟩, ⟨59, true, (137061/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 6, 8, 12, 16, 22, 33, 37, 38, 41, 42, 43, 45, 46, 50, 51, 54, 55, 56, 57, 58, 59] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 35, [16, 3, 14], ⟨146, true, (7759/25000)⟩⟩, ⟨.polynomial 36, [9, 5, 15], ⟨156, true, (159793/500000)⟩⟩, ⟨.polynomial 40, [26, 25, 11, 9, 13], ⟨15, true, (2601/20000)⟩⟩, ⟨.polynomial 41, [4, 18, 0, 20, 13], ⟨59, true, (8567/62500)⟩⟩, ⟨.polynomial 44, [9, 17, 26, 2, 6], ⟨16, true, (8739/50000)⟩⟩, ⟨.polynomial 20, [0, 27, 18], ⟨18, true, (18039/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [18, 12, 6, 31, 2, 27], ⟨79, true, (122907/1000000)⟩⟩]
def state53 : List Endpoint := [⟨79, true, (122907/1000000)⟩, ⟨18, true, (18039/50000)⟩, ⟨16, true, (8739/50000)⟩, ⟨59, true, (8567/62500)⟩, ⟨15, true, (2601/20000)⟩, ⟨156, true, (159793/500000)⟩, ⟨146, true, (7759/25000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-18039/50000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-7759/25000),[])]
def factor5 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-315061/1000000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-122907/1000000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def rel : Relation := Relation.quad (3,8,9,7) [6] false
end CoordinateRelation11
def factor11 : Polynomial := [(-1,[8, 13]), (1,[9, 12]), (-1,[2, 9]), (1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), ((-449/1000),[])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (18039/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((18039/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (7759/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((7759/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (315061/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((315061/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (122907/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((122907/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,9,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation11.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation11.rel.index facts true).getD [] = (CoordinateRelation11.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.rel.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(103143/200000)), ((31/251),(470329/1000000)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((535983/1000000),(220/251)), ((110113/250000),(852593/1000000)), ((105421/500000),(113227/200000)), ((162097/1000000),(288581/500000)), ((219283/500000),(156699/200000)), ((79179/100000),1), ((31/251),(464017/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]

def box0 : Box := [((31/251),(103143/200000)), ((31/251),(470329/1000000)), ((535779/1000000),(220/251)), ((535879/1000000),(220/251)), ((535779/1000000),(220/251)), ((535779/1000000),(220/251)), ((110103/250000),(34107/40000)), ((105401/500000),(113227/200000)), ((80759/500000),(288687/500000)), ((219283/500000),(156699/200000)), ((79179/100000),1), ((31/251),(464121/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(464121/1000000)⟩, ⟨1,0,false,(103143/200000)⟩, ⟨2,3,true,(535879/1000000)⟩, ⟨3,6,false,(34107/40000)⟩, ⟨4,7,false,(113227/200000)⟩, ⟨5,7,true,(105401/500000)⟩, ⟨6,6,true,(110103/250000)⟩, ⟨7,9,true,(219283/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(103143/200000)), ((31/251),(470329/1000000)), ((535879/1000000),(220/251)), ((535943/1000000),(220/251)), ((535879/1000000),(220/251)), ((535879/1000000),(220/251)), ((110103/250000),(852621/1000000)), ((105401/500000),(113227/200000)), ((162097/1000000),(57727/100000)), ((219283/500000),(156699/200000)), ((79179/100000),1), ((31/251),(464057/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup1 : List Cut := [⟨8,8,true,(162097/1000000)⟩, ⟨9,5,true,(535879/1000000)⟩, ⟨10,4,true,(535879/1000000)⟩, ⟨11,8,false,(57727/100000)⟩, ⟨12,2,true,(535879/1000000)⟩, ⟨0,11,false,(464057/1000000)⟩, ⟨2,3,true,(535943/1000000)⟩, ⟨3,6,false,(852621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(103143/200000)), ((31/251),(470329/1000000)), ((535943/1000000),(220/251)), ((535983/1000000),(220/251)), ((535943/1000000),(220/251)), ((535943/1000000),(220/251)), ((440439/1000000),(852621/1000000)), ((210829/1000000),(113227/200000)), ((162097/1000000),(144301/250000)), ((219283/500000),(156699/200000)), ((79179/100000),1), ((31/251),(464017/1000000)), ((31/251),(31657/55000)), ((163501/200000),1)]
def cutGroup2 : List Cut := [⟨5,7,true,(210829/1000000)⟩, ⟨6,6,true,(440439/1000000)⟩, ⟨9,5,true,(535943/1000000)⟩, ⟨10,4,true,(535943/1000000)⟩, ⟨11,8,false,(144301/250000)⟩, ⟨12,2,true,(535943/1000000)⟩, ⟨0,11,false,(464017/1000000)⟩, ⟨2,3,true,(535983/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,6,false,(852593/1000000)⟩, ⟨5,7,true,(105421/500000)⟩, ⟨6,6,true,(110113/250000)⟩, ⟨9,5,true,(535983/1000000)⟩, ⟨10,4,true,(535983/1000000)⟩, ⟨11,8,false,(288581/500000)⟩, ⟨12,2,true,(535983/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state53, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  exact coordinate_bounds p hbox hs hstate53


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.BoundsRppmmmpmmp
