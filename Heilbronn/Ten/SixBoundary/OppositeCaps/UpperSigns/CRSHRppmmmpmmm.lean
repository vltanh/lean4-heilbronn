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

/-! The scalar contradiction of the CR/SH route Rppmmmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmm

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,8) true, Bracket.fact (6,9,2) true, Bracket.fact (7,4,9) true, Bracket.fact (5,6,2) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨3, .central false, .hull 2, .central true, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (26009136967/31500500000)⟩, ⟨145, false, (232507/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (41186462732701/62750000000000)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (41186462732701/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (19949909767299/62750000000000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (267493/500000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (267493/500000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (26009136967/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((26009136967/31500500000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((41186462732701/62750000000000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,4,5) true (41186462732701/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41186462732701/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (43943823/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((43943823/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (19949909767299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-19949909767299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21563537267299/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21563537267299/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (267493/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-267493/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (5068531/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-5068531/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (5491363033/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-5491363033/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,7,8⟩
def clause : Clause := [[(-1,[35, 78]), (1,[37, 58]), (-1,[38, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(-1,[25, 578]), (1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(1,[235, 578]), (-1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,2,4,8,9⟩
def clause : Clause := [[(1,[245, 589]), (-1,[258, 459]), (-1,[259, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,1,8,9⟩
def clause : Clause := [[(-1,[125, 589]), (-1,[258, 159]), (1,[259, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (1,[18, 568]), (-1,[68, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,2,4,5,9⟩
def clause : Clause := [[(-1,[248, 589]), (1,[258, 489]), (-1,[289, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (1,[789, 35]), (-1,[389, 57]), (-1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 5 1 6
def clause : Clause := [[(-1,[125, 68]), (-1,[156, 28]), (1,[126, 58]), (-1,[256, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 5 1 7
def clause : Clause := [[(-1,[125, 78]), (-1,[157, 28]), (1,[127, 58]), (-1,[257, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (-1,[579, 28]), (1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 7 8 9
def clause : Clause := [[(-1,[78, 259]), (-1,[789, 25]), (-1,[89, 257]), (1,[79, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 4 7 9
def clause : Clause := [[(-1,[347, 259]), (1,[479, 235]), (-1,[379, 245]), (-1,[349, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 1 7 8
def clause : Clause := [[(1,[137, 258]), (-1,[178, 235]), (-1,[378, 125]), (-1,[138, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (1,[789, 235]), (-1,[389, 257]), (-1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 1 7 8 9
def clause : Clause := [[(-1,[178, 259]), (-1,[789, 125]), (-1,[189, 257]), (1,[179, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 0 5 8 9
def clause : Clause := [[(-1,[58, 379]), (-1,[589, 37]), (1,[89, 357]), (-1,[59, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 5 7 8
def clause : Clause := [[(-1,[257, 389]), (1,[578, 239]), (-1,[278, 359]), (-1,[258, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 5 0 7 8 9
def clause : Clause := [[(-1,[78, 459]), (-1,[789, 45]), (1,[89, 457]), (-1,[79, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 8 0 6 7 9
def clause : Clause := [[(1,[67, 189]), (-1,[679, 18]), (-1,[79, 168]), (-1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(-1,[346, 189]), (1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 2 5 8 9
def clause : Clause := [[(-1,[258, 679]), (-1,[589, 267]), (1,[289, 567]), (-1,[259, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 8 9 0 2 4 7
def clause : Clause := [[(-1,[24, 789]), (1,[247, 89]), (-1,[47, 289]), (-1,[27, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (1,[57, 289]), (-1,[27, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 8 9 2 5 1 7
def clause : Clause := [[(-1,[125, 789]), (1,[157, 289]), (-1,[127, 589]), (-1,[257, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def rel : Relation := Relation.supportPent (3,8,4,5,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.supportPent (3,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,5,1,7,8⟩
def clause : Clause := [[(-1,[125, 278]), (-1,[257, 128]), (1,[258, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (-1,[367, 478]), (1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,0,2,5,6⟩
def clause : Clause := [[(-1,[28, 568]), (1,[58, 268]), (-1,[68, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨8,2,5,6,7⟩
def clause : Clause := [[(-1,[258, 678]), (-1,[268, 578]), (1,[278, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨8,2,6,7,9⟩
def clause : Clause := [[(-1,[268, 789]), (1,[278, 689]), (-1,[289, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 2 5 0 3 7 8
def clause : Clause := [[(1,[37, 258]), (-1,[378, 25]), (-1,[78, 235]), (-1,[38, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 3 7 2 5 8 9
def clause : Clause := [[(-1,[258, 379]), (-1,[589, 237]), (1,[289, 357]), (-1,[259, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 3 7 4 5 1 9
def clause : Clause := [[(-1,[145, 379]), (-1,[159, 347]), (1,[149, 357]), (-1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,5,1,8,9⟩
def clause : Clause := [[(1,[145, 489]), (-1,[458, 149]), (-1,[459, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,2,1,7,8⟩
def clause : Clause := [[(-1,[125, 578]), (-1,[257, 158]), (1,[258, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (1,[78, 689]), (-1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 5 8 0 2 4 6
def clause : Clause := [[(-1,[24, 568]), (-1,[246, 58]), (1,[46, 258]), (-1,[26, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 5 8 0 2 4 7
def clause : Clause := [[(-1,[24, 578]), (1,[247, 58]), (-1,[47, 258]), (-1,[27, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C109

namespace C110
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨6,0,2,8,9⟩
def clause : Clause := [[(-1,[26, 689]), (-1,[68, 269]), (1,[69, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨6,0,7,8,9⟩
def clause : Clause := [[(1,[67, 689]), (-1,[68, 679]), (-1,[69, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨7,2,3,6,8⟩
def clause : Clause := [[(-1,[237, 678]), (1,[267, 378]), (-1,[278, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨8,0,5,6,7⟩
def clause : Clause := [[(-1,[58, 678]), (-1,[68, 578]), (1,[78, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 6 7 0 4 8 9
def clause : Clause := [[(-1,[48, 679]), (-1,[489, 67]), (1,[89, 467]), (-1,[49, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 6 7 0 5 8 9
def clause : Clause := [[(-1,[58, 679]), (-1,[589, 67]), (1,[89, 567]), (-1,[59, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(1,[267, 689]), (-1,[268, 679]), (-1,[269, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(-1,[678, 259]), (1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(-1,[27, 578]), (1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,6,8,9⟩
def clause : Clause := [[(1,[67, 789]), (-1,[78, 679]), (-1,[79, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C55.terms (by simpa [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.1
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    signed_clause hs C109.terms (by
      have h := p.upper_area.2
      norm_num [C109.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 64, 60], ⟨578, false, (226837/500000)⟩⟩, ⟨.polynomial 1, [86, 76, 85, 82, 22], ⟨37, true, (180161/1000000)⟩⟩, ⟨.polynomial 2, [94, 71, 91, 75, 27], ⟨123, true, (109711/1000000)⟩⟩, ⟨.polynomial 3, [95, 66, 93, 74, 19], ⟨28, true, (21449/200000)⟩⟩, ⟨.polynomial 4, [62, 54, 58, 56, 11], ⟨358, true, (48039/500000)⟩⟩, ⟨.polynomial 5, [95, 38, 85, 69, 15], ⟨57, true, (24451/250000)⟩⟩, ⟨.polynomial 6, [72, 57, 70, 58, 22], ⟨157, true, (108517/1000000)⟩⟩, ⟨.polynomial 7, [23, 6, 71, 2, 70], ⟨357, false, (479361/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, false, (479361/1000000)⟩, ⟨157, true, (108517/1000000)⟩, ⟨57, true, (24451/250000)⟩, ⟨358, true, (48039/500000)⟩, ⟨28, true, (21449/200000)⟩, ⟨123, true, (109711/1000000)⟩, ⟨37, true, (180161/1000000)⟩, ⟨578, false, (226837/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [78, 42, 74, 49, 10], ⟨259, true, (31131/250000)⟩⟩, ⟨.polynomial 9, [72, 50, 0, 51, 22], ⟨589, true, (115977/1000000)⟩⟩, ⟨.polynomial 10, [76, 0, 73, 44, 11], ⟨259, true, (63219/500000)⟩⟩, ⟨.polynomial 11, [69, 45, 63, 52, 13], ⟨359, true, (65847/500000)⟩⟩, ⟨.polynomial 12, [92, 42, 89, 47, 32], ⟨568, true, (6249/50000)⟩⟩, ⟨.polynomial 13, [80, 3, 72, 55, 23], ⟨489, true, (58679/500000)⟩⟩, ⟨.polynomial 14, [92, 4, 88, 48, 14], ⟨59, true, (10917/100000)⟩⟩, ⟨.polynomial 15, [61, 0, 59, 9, 60, 95, 39], ⟨789, true, (139519/1000000)⟩⟩]
def state1 : List Endpoint := [⟨789, true, (139519/1000000)⟩, ⟨59, true, (10917/100000)⟩, ⟨489, true, (58679/500000)⟩, ⟨568, true, (6249/50000)⟩, ⟨359, true, (65847/500000)⟩, ⟨259, true, (63219/500000)⟩, ⟨589, true, (115977/1000000)⟩, ⟨259, true, (31131/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 93, 52, 12, 81, 95, 37], ⟨126, true, (159409/1000000)⟩⟩, ⟨.polynomial 17, [83, 92, 10, 13, 81, 96, 38], ⟨127, true, (76133/500000)⟩⟩, ⟨.polynomial 18, [82, 92, 50, 14, 7, 93, 39], ⟨279, true, (62631/500000)⟩⟩, ⟨.polynomial 19, [49, 109, 96, 85, 98, 84, 29], ⟨16, true, (152617/1000000)⟩⟩, ⟨.polynomial 20, [95, 9, 4, 110, 94, 84, 30], ⟨79, true, (150349/1000000)⟩⟩, ⟨.polynomial 21, [76, 10, 66, 91, 74, 85, 37], ⟨479, true, (23153/200000)⟩⟩, ⟨.polynomial 22, [51, 94, 68, 88, 72, 86, 32], ⟨137, true, (178969/1000000)⟩⟩, ⟨.polynomial 23, [69, 12, 67, 87, 68, 86, 39], ⟨789, true, (167021/1000000)⟩⟩]
def state2 : List Endpoint := [⟨789, true, (167021/1000000)⟩, ⟨137, true, (178969/1000000)⟩, ⟨479, true, (23153/200000)⟩, ⟨79, true, (150349/1000000)⟩, ⟨16, true, (152617/1000000)⟩, ⟨279, true, (62631/500000)⟩, ⟨127, true, (76133/500000)⟩, ⟨126, true, (159409/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [53, 13, 0, 90, 52, 88, 34], ⟨179, true, (5759/50000)⟩⟩, ⟨.polynomial 25, [105, 70, 15, 23, 10, 71, 43], ⟨357, true, (5289/40000)⟩⟩, ⟨.polynomial 26, [90, 70, 86, 14, 89, 71, 40], ⟨578, true, (21121/125000)⟩⟩, ⟨.polynomial 26, [91, 71, 87, 15, 90, 72, 26], ⟨239, true, (280447/1000000)⟩⟩, ⟨.polynomial 27, [103, 69, 4, 111, 7, 70, 46], ⟨457, true, (617/6250)⟩⟩, ⟨.polynomial 28, [55, 108, 8, 59, 105, 58, 29], ⟨67, true, (95473/1000000)⟩⟩, ⟨.polynomial 29, [75, 92, 11, 80, 2, 59, 30], ⟨237, true, (126053/1000000)⟩⟩, ⟨.polynomial 30, [87, 59, 78, 70, 84, 61, 35], ⟨469, true, (23719/200000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (23719/200000)⟩, ⟨237, true, (126053/1000000)⟩, ⟨67, true, (95473/1000000)⟩, ⟨457, true, (617/6250)⟩, ⟨239, true, (280447/1000000)⟩, ⟨578, true, (21121/125000)⟩, ⟨357, true, (5289/40000)⟩, ⟨179, true, (5759/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (23719/200000)⟩, ⟨237, true, (126053/1000000)⟩, ⟨67, true, (95473/1000000)⟩, ⟨457, true, (617/6250)⟩, ⟨578, true, (21121/125000)⟩, ⟨357, true, (5289/40000)⟩, ⟨179, true, (5759/50000)⟩, ⟨789, true, (167021/1000000)⟩, ⟨137, true, (178969/1000000)⟩, ⟨479, true, (23153/200000)⟩, ⟨79, true, (150349/1000000)⟩, ⟨16, true, (152617/1000000)⟩, ⟨279, true, (62631/500000)⟩, ⟨127, true, (76133/500000)⟩, ⟨126, true, (159409/1000000)⟩, ⟨59, true, (10917/100000)⟩, ⟨489, true, (58679/500000)⟩, ⟨568, true, (6249/50000)⟩, ⟨359, true, (65847/500000)⟩, ⟨259, true, (63219/500000)⟩, ⟨589, true, (115977/1000000)⟩, ⟨357, false, (479361/1000000)⟩, ⟨28, true, (21449/200000)⟩, ⟨123, true, (109711/1000000)⟩, ⟨37, true, (180161/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (267493/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 28, 29, 30, 32, 35, 37, 38, 39, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 66, 69, 70, 72, 73, 74, 75, 77, 78, 79, 80, 81, 84, 86, 87, 88, 89, 90, 91, 93, 95, 96, 98, 99, 100, 101, 103, 105, 106, 109, 110, 112, 114, 118, 119, 120, 121, 122, 123, 124] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [78, 50, 76, 62, 23, 53, 29], ⟨267, true, (12251/125000)⟩⟩, ⟨.polynomial 32, [72, 46, 21, 0, 20, 47, 32], ⟨567, true, (5001/50000)⟩⟩, ⟨.polynomial 33, [91, 9, 85, 71, 87, 18, 40], ⟨247, true, (119307/1000000)⟩⟩, ⟨.polynomial 34, [91, 10, 75, 82, 88, 23, 34], ⟨57, true, (119161/1000000)⟩⟩, ⟨.polynomial 35, [77, 11, 17, 24, 76, 51, 35], ⟨157, true, (115233/1000000)⟩⟩, ⟨.polynomial 36, [88, 1, 8], ⟨45, true, (310881/1000000)⟩⟩, ⟨.polynomial 37, [2, 8, 4], ⟨56, true, (157327/500000)⟩⟩, ⟨.polynomial 38, [18, 87, 56], ⟨18, true, (338617/1000000)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (338617/1000000)⟩, ⟨56, true, (157327/500000)⟩, ⟨45, true, (310881/1000000)⟩, ⟨157, true, (115233/1000000)⟩, ⟨57, true, (119161/1000000)⟩, ⟨247, true, (119307/1000000)⟩, ⟨567, true, (5001/50000)⟩, ⟨267, true, (12251/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [10, 88, 54], ⟨78, true, (281473/1000000)⟩⟩, ⟨.polynomial 40, [11, 19, 54], ⟨69, true, (169411/500000)⟩⟩, ⟨.polynomial 41, [20, 48, 17], ⟨78, false, (4473/8000)⟩⟩, ⟨.polynomial 42, [12, 83, 16], ⟨235, true, (175639/500000)⟩⟩, ⟨.polynomial 43, [13, 24, 70], ⟨239, true, (68863/200000)⟩⟩, ⟨.polynomial 44, [10, 85, 16], ⟨245, true, (311027/1000000)⟩⟩, ⟨.polynomial 45, [86, 13, 12], ⟨256, true, (72757/250000)⟩⟩, ⟨.polynomial 46, [29, 85, 64], ⟨128, true, (345409/1000000)⟩⟩]
def state5 : List Endpoint := [⟨128, true, (345409/1000000)⟩, ⟨256, true, (72757/250000)⟩, ⟨245, true, (311027/1000000)⟩, ⟨239, true, (68863/200000)⟩, ⟨235, true, (175639/500000)⟩, ⟨78, false, (4473/8000)⟩, ⟨69, true, (169411/500000)⟩, ⟨78, true, (281473/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [15, 86, 62], ⟨278, true, (35501/125000)⟩⟩, ⟨.polynomial 48, [16, 29, 62], ⟨269, true, (31627/100000)⟩⟩, ⟨.polynomial 49, [84, 78, 18], ⟨349, true, (60919/200000)⟩⟩, ⟨.polynomial 50, [27, 77, 25], ⟨139, true, (387149/1000000)⟩⟩, ⟨.polynomial 51, [15, 24, 68], ⟨158, true, (377201/1000000)⟩⟩, ⟨.polynomial 52, [80, 10], ⟨38, true, (126511/1000000)⟩⟩, ⟨.polynomial 53, [81, 43], ⟨358, true, (29653/200000)⟩⟩, ⟨.polynomial 54, [88, 53], ⟨357, true, (76089/500000)⟩⟩]
def state6 : List Endpoint := [⟨357, true, (76089/500000)⟩, ⟨358, true, (29653/200000)⟩, ⟨38, true, (126511/1000000)⟩, ⟨158, true, (377201/1000000)⟩, ⟨139, true, (387149/1000000)⟩, ⟨349, true, (60919/200000)⟩, ⟨269, true, (31627/100000)⟩, ⟨278, true, (35501/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [102], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 56, [92], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [70, 2, 22, 50, 107, 6, 77], ⟨179, true, (13299/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [70, 85, 37, 51, 21, 95, 82], ⟨457, true, (61303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [71, 86, 38, 52, 110, 5, 48], ⟨578, true, (185807/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [71, 1, 25, 112, 115, 104, 14], ⟨267, true, (60529/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 47, 110, 23, 120, 18, 107], ⟨236, true, (30101/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 2, 22, 27, 121, 19, 108], ⟨237, true, (87971/500000)⟩⟩]
def state7 : List Endpoint := [⟨237, true, (87971/500000)⟩, ⟨236, true, (30101/250000)⟩, ⟨267, true, (60529/500000)⟩, ⟨578, true, (185807/1000000)⟩, ⟨457, true, (61303/500000)⟩, ⟨179, true, (13299/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 0,9, false⟩, [72, 81, 112, 43, 113, 70], ⟨69, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 5,8, true⟩, [73, 82, 113, 44, 115, 12], ⟨568, true, (132301/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 1,9, false⟩, [74, 83, 114, 45, 73, 59], ⟨169, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [2, 80, 45, 37, 117, 1, 55], ⟨578, true, (101327/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [25, 82, 116, 38, 118, 0], ⟨568, true, (149141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [26, 83, 117, 39, 116, 44], ⟨689, true, (71607/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [76, 0, 28, 118, 122, 69], ⟨269, false, (623783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [77, 46, 49, 30, 33, 95, 94], ⟨457, true, (67259/500000)⟩⟩]
def state8 : List Endpoint := [⟨457, true, (67259/500000)⟩, ⟨269, false, (623783/1000000)⟩, ⟨689, true, (71607/500000)⟩, ⟨568, true, (149141/1000000)⟩, ⟨578, true, (101327/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨568, true, (132301/1000000)⟩, ⟨69, false, (1297/2000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨457, true, (67259/500000)⟩, ⟨269, false, (623783/1000000)⟩, ⟨568, true, (149141/1000000)⟩, ⟨578, true, (101327/500000)⟩, ⟨169, false, (573089/1000000)⟩, ⟨237, true, (87971/500000)⟩, ⟨236, true, (30101/250000)⟩, ⟨267, true, (60529/500000)⟩, ⟨179, true, (13299/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (279/1000)⟩, ⟨357, true, (76089/500000)⟩, ⟨358, true, (29653/200000)⟩, ⟨38, true, (126511/1000000)⟩, ⟨349, true, (60919/200000)⟩, ⟨269, true, (31627/100000)⟩, ⟨278, true, (35501/125000)⟩, ⟨128, true, (345409/1000000)⟩, ⟨245, true, (311027/1000000)⟩, ⟨239, true, (68863/200000)⟩, ⟨78, true, (281473/1000000)⟩, ⟨18, true, (338617/1000000)⟩, ⟨247, true, (119307/1000000)⟩, ⟨567, true, (5001/50000)⟩, ⟨789, true, (167021/1000000)⟩, ⟨137, true, (178969/1000000)⟩, ⟨479, true, (23153/200000)⟩, ⟨279, true, (62631/500000)⟩, ⟨59, true, (10917/100000)⟩, ⟨489, true, (58679/500000)⟩, ⟨359, true, (65847/500000)⟩, ⟨589, true, (115977/1000000)⟩, ⟨28, true, (21449/200000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (267493/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (267493/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 3, 4, 5, 8, 9, 10, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 31, 32, 37, 38, 47, 48, 49, 52, 55, 56, 58, 60, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 3,8, true⟩, [44, 11, 77, 5, 43, 35], ⟨378, false, (24023/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [45, 12, 78, 6, 80, 71, 63], ⟨478, true, (13059/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [46, 13, 79, 7, 80, 71], ⟨157, true, (33881/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,7, true⟩, [44, 61, 78, 83, 92, 90, 23], ⟨67, true, (119557/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,5, true⟩, [44, 7, 20, 81, 95, 90], ⟨57, true, (24191/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,9, true⟩, [45, 8, 21, 82, 93, 33, 88], ⟨79, true, (21323/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,1, true⟩, [46, 9, 22, 83, 84, 23], ⟨127, true, (39277/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,8, true⟩, [47, 10, 23, 84, 47], ⟨278, false, (26501/50000)⟩⟩]
def state9 : List Endpoint := [⟨278, false, (26501/50000)⟩, ⟨127, true, (39277/250000)⟩, ⟨79, true, (21323/125000)⟩, ⟨57, true, (24191/200000)⟩, ⟨67, true, (119557/1000000)⟩, ⟨157, true, (33881/250000)⟩, ⟨478, true, (13059/100000)⟩, ⟨378, false, (24023/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [48, 11, 24, 85, 53, 46, 78], ⟨347, false, (508111/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [49, 12, 25, 86, 53, 21], ⟨357, false, (392469/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [11, 62, 37, 17, 86, 12, 41], ⟨578, true, (104407/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [3, 64, 86, 18, 29, 11, 73], ⟨456, true, (138541/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 5,8, true⟩, [4, 65, 87, 19, 88, 1], ⟨568, true, (39603/250000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 8,9, false⟩, [5, 66, 88, 20, 87, 37], ⟨689, true, (151079/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [53, 0, 29, 89, 104, 35, 99], ⟨16, true, (181627/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 39, 42, 31, 33, 77, 76], ⟨457, true, (67273/500000)⟩⟩]
def state10 : List Endpoint := [⟨457, true, (67273/500000)⟩, ⟨16, true, (181627/1000000)⟩, ⟨689, true, (151079/1000000)⟩, ⟨568, true, (39603/250000)⟩, ⟨456, true, (138541/1000000)⟩, ⟨578, true, (104407/500000)⟩, ⟨357, false, (392469/1000000)⟩, ⟨347, false, (508111/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 76, 41, 87, 109, 108, 106], ⟨27, true, (21921/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [54, 77, 42, 88, 47, 78, 74], ⟨579, true, (19421/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [9, 77, 86, 90, 111, 110, 1], ⟨26, true, (27731/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 78, 87, 91, 29, 100, 12], ⟨126, true, (248581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [11, 79, 88, 92, 93, 45], ⟨136, true, (7989/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [20, 74, 88, 89, 92, 19], ⟨467, true, (49551/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,9, false⟩, [21, 75, 89, 90, 36, 48, 51], ⟨469, true, (80919/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [27, 75, 31, 79, 33, 29, 42], ⟨237, true, (45619/250000)⟩⟩]
def state11 : List Endpoint := [⟨237, true, (45619/250000)⟩, ⟨469, true, (80919/500000)⟩, ⟨467, true, (49551/500000)⟩, ⟨136, true, (7989/50000)⟩, ⟨126, true, (248581/1000000)⟩, ⟨26, true, (27731/250000)⟩, ⟨579, true, (19421/200000)⟩, ⟨27, true, (21921/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [111, 19, 8], ⟨45, true, (348501/1000000)⟩⟩, ⟨.polynomial 58, [10, 109, 80], ⟨18, true, (367627/1000000)⟩⟩, ⟨.polynomial 59, [22, 20, 78], ⟨69, true, (383141/1000000)⟩⟩, ⟨.polynomial 60, [23, 111, 80], ⟨78, true, (305557/1000000)⟩⟩, ⟨.polynomial 61, [34, 108, 100], ⟨234, true, (76601/250000)⟩⟩, ⟨.polynomial 62, [5, 106, 40], ⟨235, true, (213827/500000)⟩⟩, ⟨.polynomial 63, [6, 57, 94], ⟨239, true, (200369/500000)⟩⟩, ⟨.polynomial 64, [53, 108, 15], ⟨245, true, (346853/1000000)⟩⟩]
def state12 : List Endpoint := [⟨245, true, (346853/1000000)⟩, ⟨239, true, (200369/500000)⟩, ⟨235, true, (213827/500000)⟩, ⟨234, true, (76601/250000)⟩, ⟨78, true, (305557/1000000)⟩, ⟨69, true, (383141/1000000)⟩, ⟨18, true, (367627/1000000)⟩, ⟨45, true, (348501/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨245, true, (346853/1000000)⟩, ⟨239, true, (200369/500000)⟩, ⟨235, true, (213827/500000)⟩, ⟨234, true, (76601/250000)⟩, ⟨78, true, (305557/1000000)⟩, ⟨69, true, (383141/1000000)⟩, ⟨18, true, (367627/1000000)⟩, ⟨45, true, (348501/1000000)⟩, ⟨469, true, (80919/500000)⟩, ⟨467, true, (49551/500000)⟩, ⟨136, true, (7989/50000)⟩, ⟨126, true, (248581/1000000)⟩, ⟨26, true, (27731/250000)⟩, ⟨579, true, (19421/200000)⟩, ⟨27, true, (21921/200000)⟩, ⟨457, true, (67273/500000)⟩, ⟨689, true, (151079/1000000)⟩, ⟨568, true, (39603/250000)⟩, ⟨456, true, (138541/1000000)⟩, ⟨578, true, (104407/500000)⟩, ⟨357, false, (392469/1000000)⟩, ⟨157, true, (33881/250000)⟩, ⟨478, true, (13059/100000)⟩, ⟨378, false, (24023/62500)⟩, ⟨267, true, (60529/500000)⟩, ⟨179, true, (13299/100000)⟩, ⟨145, false, (153/500)⟩, ⟨38, true, (126511/1000000)⟩, ⟨567, true, (5001/50000)⟩, ⟨789, true, (167021/1000000)⟩, ⟨279, true, (62631/500000)⟩, ⟨59, true, (10917/100000)⟩, ⟨28, true, (21449/200000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 29, 30, 31, 39, 40, 41, 45, 55, 56, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [72, 24, 28], ⟨256, true, (157039/500000)⟩⟩, ⟨.polynomial 0, [41, 73, 20], ⟨278, false, (26193/50000)⟩⟩, ⟨.polynomial 66, [13, 72, 56], ⟨128, true, (434581/1000000)⟩⟩, ⟨.polynomial 67, [27, 33, 54], ⟨269, true, (8483/25000)⟩⟩, ⟨.polynomial 68, [28, 74, 56], ⟨278, true, (153529/500000)⟩⟩, ⟨.polynomial 69, [72, 70, 14], ⟨347, true, (142551/500000)⟩⟩, ⟨.polynomial 70, [73, 69, 14], ⟨349, true, (173919/500000)⟩⟩, ⟨.polynomial 71, [17, 71, 61], ⟨138, true, (17289/50000)⟩⟩]
def state13 : List Endpoint := [⟨138, true, (17289/50000)⟩, ⟨349, true, (173919/500000)⟩, ⟨347, true, (142551/500000)⟩, ⟨278, true, (153529/500000)⟩, ⟨269, true, (8483/25000)⟩, ⟨128, true, (434581/1000000)⟩, ⟨278, false, (26193/50000)⟩, ⟨256, true, (157039/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [72, 71, 24], ⟨389, true, (337079/1000000)⟩⟩, ⟨.polynomial 73, [66, 31, 62], ⟨148, true, (31659/100000)⟩⟩, ⟨.polynomial 74, [31, 29, 63], ⟨158, true, (218669/500000)⟩⟩, ⟨.polynomial 75, [64, 36, 40], ⟨189, true, (393011/1000000)⟩⟩, ⟨.polynomial 76, [92, 91, 43, 18, 57], ⟨15, true, (4777/40000)⟩⟩, ⟨.polynomial 77, [86, 8, 85, 10, 53], ⟨127, true, (35349/200000)⟩⟩, ⟨.polynomial 5, [98, 33, 94, 86, 54], ⟨57, true, (7641/62500)⟩⟩, ⟨.polynomial 78, [22, 70, 2, 73, 41], ⟨59, true, (35553/250000)⟩⟩]
def state14 : List Endpoint := [⟨59, true, (35553/250000)⟩, ⟨57, true, (7641/62500)⟩, ⟨127, true, (35349/200000)⟩, ⟨15, true, (4777/40000)⟩, ⟨189, true, (393011/1000000)⟩, ⟨158, true, (218669/500000)⟩, ⟨148, true, (31659/100000)⟩, ⟨389, true, (337079/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [16, 71, 89, 74, 42], ⟨259, true, (3279/15625)⟩⟩, ⟨.polynomial 79, [76, 72, 75, 6, 43], ⟨589, true, (161181/1000000)⟩⟩, ⟨.polynomial 80, [12, 70, 83, 40, 41], ⟨467, true, (100579/1000000)⟩⟩, ⟨.polynomial 81, [51, 36, 97, 90, 66], ⟨268, true, (93019/1000000)⟩⟩, ⟨.polynomial 13, [94, 2, 89, 79, 60], ⟨489, true, (16579/125000)⟩⟩, ⟨.polynomial 82, [92, 73, 1, 40, 19], ⟨568, true, (80141/500000)⟩⟩, ⟨.polynomial 83, [2, 51, 91, 74, 20], ⟨689, true, (152861/1000000)⟩⟩, ⟨.polynomial 18, [95, 100, 36, 55, 6, 27, 70], ⟨279, true, (39669/250000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (39669/250000)⟩, ⟨689, true, (152861/1000000)⟩, ⟨568, true, (80141/500000)⟩, ⟨489, true, (16579/125000)⟩, ⟨268, true, (93019/1000000)⟩, ⟨467, true, (100579/1000000)⟩, ⟨589, true, (161181/1000000)⟩, ⟨259, true, (3279/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [9, 100, 43, 110, 28, 26, 71], ⟨237, true, (184213/1000000)⟩⟩, ⟨.polynomial 85, [87, 109, 29, 27, 52, 97, 65], ⟨37, true, (231417/1000000)⟩⟩, ⟨.polynomial 19, [80, 110, 104, 99, 32, 25, 66], ⟨16, true, (198183/1000000)⟩⟩, ⟨.polynomial 20, [31, 10, 56, 111, 104, 99, 67], ⟨79, true, (191093/1000000)⟩⟩, ⟨.polynomial 21, [22, 11, 89, 28, 21, 100, 71], ⟨479, true, (165257/1000000)⟩⟩, ⟨.polynomial 22, [82, 31, 91, 102, 21, 101, 69], ⟨137, true, (101617/500000)⟩⟩, ⟨.polynomial 23, [92, 13, 21, 102, 91, 101, 73], ⟨789, true, (205103/1000000)⟩⟩, ⟨.polynomial 24, [84, 14, 0, 104, 19, 103, 71], ⟨179, true, (153267/1000000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (153267/1000000)⟩, ⟨789, true, (205103/1000000)⟩, ⟨137, true, (101617/500000)⟩, ⟨479, true, (165257/1000000)⟩, ⟨79, true, (191093/1000000)⟩, ⟨16, true, (198183/1000000)⟩, ⟨37, true, (231417/1000000)⟩, ⟨237, true, (184213/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [103, 93, 14, 7, 15, 94, 71], ⟨357, true, (21789/125000)⟩⟩, ⟨.polynomial 87, [93, 94, 88, 27, 91, 3, 53], ⟨149, true, (72491/500000)⟩⟩, ⟨.polynomial 88, [91, 25, 87, 27, 24, 95, 68], ⟨478, true, (26997/200000)⟩⟩, ⟨.polynomial 28, [86, 41, 7, 89, 40, 88, 68], ⟨67, true, (63473/500000)⟩⟩, ⟨.polynomial 29, [97, 33, 12, 28, 37, 89, 69], ⟨237, true, (192103/1000000)⟩⟩, ⟨.polynomial 89, [88, 34, 13, 91, 33, 90, 70], ⟨267, true, (25139/200000)⟩⟩, ⟨.polynomial 32, [109, 89, 20, 0, 21, 90, 77], ⟨567, true, (119017/1000000)⟩⟩, ⟨.polynomial 33, [124, 8, 120, 108, 53, 18, 84], ⟨247, true, (26203/200000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (26203/200000)⟩, ⟨567, true, (119017/1000000)⟩, ⟨267, true, (25139/200000)⟩, ⟨237, true, (192103/1000000)⟩, ⟨67, true, (63473/500000)⟩, ⟨478, true, (26997/200000)⟩, ⟨149, true, (72491/500000)⟩, ⟨357, true, (21789/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨247, true, (26203/200000)⟩, ⟨567, true, (119017/1000000)⟩, ⟨267, true, (25139/200000)⟩, ⟨237, true, (192103/1000000)⟩, ⟨67, true, (63473/500000)⟩, ⟨478, true, (26997/200000)⟩, ⟨149, true, (72491/500000)⟩, ⟨357, true, (21789/125000)⟩, ⟨179, true, (153267/1000000)⟩, ⟨789, true, (205103/1000000)⟩, ⟨137, true, (101617/500000)⟩, ⟨479, true, (165257/1000000)⟩, ⟨79, true, (191093/1000000)⟩, ⟨16, true, (198183/1000000)⟩, ⟨37, true, (231417/1000000)⟩, ⟨279, true, (39669/250000)⟩, ⟨689, true, (152861/1000000)⟩, ⟨568, true, (80141/500000)⟩, ⟨489, true, (16579/125000)⟩, ⟨268, true, (93019/1000000)⟩, ⟨467, true, (100579/1000000)⟩, ⟨589, true, (161181/1000000)⟩, ⟨259, true, (3279/15625)⟩, ⟨59, true, (35553/250000)⟩, ⟨127, true, (35349/200000)⟩, ⟨189, true, (393011/1000000)⟩, ⟨234, true, (76601/250000)⟩, ⟨126, true, (248581/1000000)⟩, ⟨26, true, (27731/250000)⟩, ⟨27, true, (21921/200000)⟩, ⟨457, true, (67273/500000)⟩, ⟨456, true, (138541/1000000)⟩, ⟨357, false, (392469/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨28, true, (21449/200000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (41186462732701/62750000000000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 43, 51, 52, 54, 55, 58, 60, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [83, 9, 72, 76, 29, 21, 41], ⟨57, true, (26917/200000)⟩⟩, ⟨.polynomial 35, [74, 10, 25, 22, 73, 26, 42], ⟨157, true, (30923/200000)⟩⟩, ⟨.polynomial 36, [82, 1, 32], ⟨45, true, (362131/1000000)⟩⟩, ⟨.polynomial 90, [83, 15, 14], ⟨49, true, (8987/20000)⟩⟩, ⟨.polynomial 38, [17, 81, 60], ⟨18, true, (384183/1000000)⟩⟩, ⟨.polynomial 39, [9, 82, 59], ⟨78, true, (156473/500000)⟩⟩, ⟨.polynomial 40, [10, 18, 59], ⟨69, true, (411039/1000000)⟩⟩, ⟨.polynomial 91, [84, 54, 23], ⟨69, false, (315317/500000)⟩⟩]
def state18 : List Endpoint := [⟨69, false, (315317/500000)⟩, ⟨69, true, (411039/1000000)⟩, ⟨78, true, (156473/500000)⟩, ⟨18, true, (384183/1000000)⟩, ⟨49, true, (8987/20000)⟩, ⟨45, true, (362131/1000000)⟩, ⟨157, true, (30923/200000)⟩, ⟨57, true, (26917/200000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 41, [20, 55, 17], ⟨78, false, (480299/1000000)⟩⟩, ⟨.polynomial 41, [3, 21, 18], ⟨89, true, (354571/500000)⟩⟩, ⟨.polynomial 42, [13, 82, 17], ⟨235, true, (91883/200000)⟩⟩, ⟨.polynomial 45, [83, 13, 12], ⟨256, true, (21107/62500)⟩⟩, ⟨.polynomial 46, [39, 31, 68], ⟨128, true, (2173/5000)⟩⟩, ⟨.polynomial 47, [15, 32, 67], ⟨278, true, (155857/500000)⟩⟩, ⟨.polynomial 48, [16, 29, 67], ⟨269, true, (377371/1000000)⟩⟩, ⟨.polynomial 92, [83, 81, 35], ⟨347, true, (286579/1000000)⟩⟩]
def state19 : List Endpoint := [⟨347, true, (286579/1000000)⟩, ⟨269, true, (377371/1000000)⟩, ⟨278, true, (155857/500000)⟩, ⟨128, true, (2173/5000)⟩, ⟨256, true, (21107/62500)⟩, ⟨235, true, (91883/200000)⟩, ⟨89, true, (354571/500000)⟩, ⟨78, false, (480299/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 93, [75, 21, 71], ⟨148, true, (64197/200000)⟩⟩, ⟨.polynomial 94, [72, 25, 26], ⟨189, true, (45137/100000)⟩⟩, ⟨.polynomial 52, [81, 9], ⟨38, true, (148009/1000000)⟩⟩, ⟨.polynomial 53, [82, 51], ⟨358, true, (171963/1000000)⟩⟩, ⟨.polynomial 55, [46], ⟨123, true, (76601/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [72, 83, 33, 35, 100, 1, 42], ⟨578, true, (222673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [72, 52, 21, 102, 50, 96, 10], ⟨267, true, (131347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 1, 17, 22, 108, 12, 98], ⟨237, true, (8953/40000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (8953/40000)⟩, ⟨267, true, (131347/1000000)⟩, ⟨578, true, (222673/1000000)⟩, ⟨123, true, (76601/250000)⟩, ⟨358, true, (171963/1000000)⟩, ⟨38, true, (148009/1000000)⟩, ⟨189, true, (45137/100000)⟩, ⟨148, true, (64197/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [16, 77, 36, 28, 21, 55, 84], ⟨457, true, (18311/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [17, 78, 37, 29, 104, 42, 46], ⟨578, true, (23917/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [17, 80, 103, 30, 23, 1, 87], ⟨456, true, (38867/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [18, 81, 104, 31, 23, 38, 45], ⟨469, true, (8011/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [19, 82, 105, 32, 107, 2], ⟨568, true, (180689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [20, 83, 106, 33, 19, 38], ⟨689, true, (2766/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [77, 0, 23, 107, 64, 100], ⟨268, true, (1489/15625)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [78, 1, 24, 108, 112, 72], ⟨269, false, (293039/500000)⟩⟩]
def state21 : List Endpoint := [⟨269, false, (293039/500000)⟩, ⟨268, true, (1489/15625)⟩, ⟨689, true, (2766/15625)⟩, ⟨568, true, (180689/1000000)⟩, ⟨469, true, (8011/40000)⟩, ⟨456, true, (38867/250000)⟩, ⟨578, true, (23917/100000)⟩, ⟨457, true, (18311/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨269, false, (293039/500000)⟩, ⟨268, true, (1489/15625)⟩, ⟨689, true, (2766/15625)⟩, ⟨568, true, (180689/1000000)⟩, ⟨469, true, (8011/40000)⟩, ⟨456, true, (38867/250000)⟩, ⟨578, true, (23917/100000)⟩, ⟨237, true, (8953/40000)⟩, ⟨267, true, (131347/1000000)⟩, ⟨123, true, (76601/250000)⟩, ⟨358, true, (171963/1000000)⟩, ⟨38, true, (148009/1000000)⟩, ⟨189, true, (45137/100000)⟩, ⟨148, true, (64197/200000)⟩, ⟨347, true, (286579/1000000)⟩, ⟨269, true, (377371/1000000)⟩, ⟨278, true, (155857/500000)⟩, ⟨128, true, (2173/5000)⟩, ⟨78, false, (480299/1000000)⟩, ⟨78, true, (156473/500000)⟩, ⟨18, true, (384183/1000000)⟩, ⟨45, true, (362131/1000000)⟩, ⟨157, true, (30923/200000)⟩, ⟨57, true, (26917/200000)⟩, ⟨247, true, (26203/200000)⟩, ⟨567, true, (119017/1000000)⟩, ⟨149, true, (72491/500000)⟩, ⟨357, true, (21789/125000)⟩, ⟨789, true, (205103/1000000)⟩, ⟨137, true, (101617/500000)⟩, ⟨79, true, (191093/1000000)⟩, ⟨37, true, (231417/1000000)⟩, ⟨279, true, (39669/250000)⟩, ⟨467, true, (100579/1000000)⟩, ⟨589, true, (161181/1000000)⟩, ⟨259, true, (3279/15625)⟩, ⟨59, true, (35553/250000)⟩, ⟨127, true, (35349/200000)⟩, ⟨145, false, (153/500)⟩, ⟨28, true, (21449/200000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨29, true, (5068531/50200000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 23, 26, 27, 29, 30, 31, 32, 33, 38, 39, 41, 42, 44, 46, 47, 52, 53, 54, 55, 56, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [52, 28, 30, 19, 81, 46], ⟨279, false, (334819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [53, 29, 31, 20, 22, 65, 64], ⟨457, true, (155977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 64, 39, 26, 37, 65, 62], ⟨579, true, (52699/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,1, true⟩, [50, 9, 19, 77, 78, 20], ⟨127, true, (35737/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [51, 10, 20, 78, 55, 49, 74], ⟨347, false, (7837/15625)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [52, 11, 21, 79, 55, 15], ⟨357, false, (364533/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [53, 12, 22, 80, 55, 48], ⟨378, false, (75873/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [7, 63, 39, 15, 80, 10, 41], ⟨578, true, (251011/1000000)⟩⟩]
def state22 : List Endpoint := [⟨578, true, (251011/1000000)⟩, ⟨378, false, (75873/200000)⟩, ⟨357, false, (364533/1000000)⟩, ⟨347, false, (7837/15625)⟩, ⟨127, true, (35737/200000)⟩, ⟨579, true, (52699/500000)⟩, ⟨457, true, (155977/1000000)⟩, ⟨279, false, (334819/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [54, 10, 23, 9, 90, 28, 87], ⟨16, true, (218367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [53, 71, 38, 23, 94, 93, 91], ⟨27, true, (111857/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [5, 43, 79, 81, 95, 94, 0], ⟨26, true, (4463/40000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 44, 80, 82, 83, 40], ⟨136, true, (166363/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [55, 34, 41, 39, 82, 76, 25], ⟨478, true, (6917/50000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [6, 70, 81, 82, 44, 32], ⟨67, true, (16681/125000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,1, true⟩, [7, 71, 82, 83, 23, 10, 31], ⟨126, true, (272731/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [8, 72, 83, 84, 29, 2], ⟨467, true, (104167/1000000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (104167/1000000)⟩, ⟨126, true, (272731/1000000)⟩, ⟨67, true, (16681/125000)⟩, ⟨478, true, (6917/50000)⟩, ⟨136, true, (166363/1000000)⟩, ⟨26, true, (4463/40000)⟩, ⟨27, true, (111857/1000000)⟩, ⟨16, true, (218367/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [96, 39, 14], ⟨45, true, (191781/500000)⟩⟩, ⟨.polynomial 95, [40, 36, 9], ⟨58, true, (349271/500000)⟩⟩, ⟨.polynomial 58, [9, 96, 77], ⟨18, true, (404367/1000000)⟩⟩, ⟨.polynomial 59, [5, 49, 75], ⟨69, true, (417541/1000000)⟩⟩, ⟨.polynomial 60, [6, 98, 77], ⟨78, true, (39931/125000)⟩⟩, ⟨.polynomial 96, [0, 51, 49], ⟨89, true, (178911/250000)⟩⟩, ⟨.polynomial 62, [29, 96, 49], ⟨235, true, (491137/1000000)⟩⟩, ⟨.polynomial 64, [47, 97, 21], ⟨245, true, (47499/125000)⟩⟩]
def state24 : List Endpoint := [⟨245, true, (47499/125000)⟩, ⟨235, true, (491137/1000000)⟩, ⟨89, true, (178911/250000)⟩, ⟨78, true, (39931/125000)⟩, ⟨69, true, (417541/1000000)⟩, ⟨18, true, (404367/1000000)⟩, ⟨58, true, (349271/500000)⟩, ⟨45, true, (191781/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 65, [98, 32, 49], ⟨256, true, (85841/250000)⟩⟩, ⟨.polynomial 0, [72, 99, 17], ⟨278, false, (481663/1000000)⟩⟩, ⟨.polynomial 66, [11, 27, 85], ⟨128, true, (461027/1000000)⟩⟩, ⟨.polynomial 67, [35, 59, 83], ⟨269, true, (383023/1000000)⟩⟩, ⟨.polynomial 69, [99, 97, 12], ⟨347, true, (290167/1000000)⟩⟩, ⟨.polynomial 70, [100, 96, 33], ⟨349, true, (15451/40000)⟩⟩, ⟨.polynomial 71, [18, 98, 89], ⟨138, true, (352363/1000000)⟩⟩, ⟨.polynomial 72, [99, 98, 33], ⟨389, true, (22689/62500)⟩⟩]
def state25 : List Endpoint := [⟨389, true, (22689/62500)⟩, ⟨138, true, (352363/1000000)⟩, ⟨349, true, (15451/40000)⟩, ⟨347, true, (290167/1000000)⟩, ⟨269, true, (383023/1000000)⟩, ⟨128, true, (461027/1000000)⟩, ⟨278, false, (481663/1000000)⟩, ⟨256, true, (85841/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨389, true, (22689/62500)⟩, ⟨138, true, (352363/1000000)⟩, ⟨349, true, (15451/40000)⟩, ⟨347, true, (290167/1000000)⟩, ⟨269, true, (383023/1000000)⟩, ⟨128, true, (461027/1000000)⟩, ⟨278, false, (481663/1000000)⟩, ⟨256, true, (85841/250000)⟩, ⟨245, true, (47499/125000)⟩, ⟨235, true, (491137/1000000)⟩, ⟨89, true, (178911/250000)⟩, ⟨78, true, (39931/125000)⟩, ⟨69, true, (417541/1000000)⟩, ⟨18, true, (404367/1000000)⟩, ⟨58, true, (349271/500000)⟩, ⟨45, true, (191781/500000)⟩, ⟨478, true, (6917/50000)⟩, ⟨26, true, (4463/40000)⟩, ⟨27, true, (111857/1000000)⟩, ⟨578, true, (251011/1000000)⟩, ⟨378, false, (75873/200000)⟩, ⟨357, false, (364533/1000000)⟩, ⟨579, true, (52699/500000)⟩, ⟨457, true, (155977/1000000)⟩, ⟨279, false, (334819/1000000)⟩, ⟨568, true, (180689/1000000)⟩, ⟨456, true, (38867/250000)⟩, ⟨237, true, (8953/40000)⟩, ⟨358, true, (171963/1000000)⟩, ⟨38, true, (148009/1000000)⟩, ⟨189, true, (45137/100000)⟩, ⟨78, false, (480299/1000000)⟩, ⟨157, true, (30923/200000)⟩, ⟨247, true, (26203/200000)⟩, ⟨149, true, (72491/500000)⟩, ⟨789, true, (205103/1000000)⟩, ⟨59, true, (35553/250000)⟩, ⟨145, false, (153/500)⟩, ⟨28, true, (21449/200000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 21, 22, 24, 25, 26, 29, 30, 31, 35, 37, 39, 42, 43, 44, 50, 54, 56, 58, 60, 68, 70, 71, 72, 73, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 73, [58, 16, 54], ⟨148, true, (16217/50000)⟩⟩, ⟨.polynomial 74, [33, 20, 55], ⟨158, true, (249313/500000)⟩⟩, ⟨.polynomial 97, [79, 12, 40, 77, 51], ⟨29, true, (101633/1000000)⟩⟩, ⟨.polynomial 76, [17, 78, 39, 16, 51], ⟨15, true, (139727/1000000)⟩⟩, ⟨.polynomial 98, [64, 38, 63, 3, 41], ⟨489, true, (142637/1000000)⟩⟩, ⟨.polynomial 78, [20, 61, 1, 64, 42], ⟨59, true, (79519/500000)⟩⟩, ⟨.polynomial 99, [15, 66, 14, 34, 49], ⟨345, true, (6723/50000)⟩⟩, ⟨.polynomial 8, [15, 63, 78, 66, 44], ⟨259, true, (219927/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (219927/1000000)⟩, ⟨345, true, (6723/50000)⟩, ⟨59, true, (79519/500000)⟩, ⟨489, true, (142637/1000000)⟩, ⟨15, true, (139727/1000000)⟩, ⟨29, true, (101633/1000000)⟩, ⟨158, true, (249313/500000)⟩, ⟨148, true, (16217/50000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 100, [79, 27, 78, 6, 51], ⟨157, true, (20079/125000)⟩⟩, ⟨.polynomial 79, [69, 65, 68, 7, 46], ⟨589, true, (179807/1000000)⟩⟩, ⟨.polynomial 80, [13, 63, 75, 26, 30], ⟨467, true, (52523/500000)⟩⟩, ⟨.polynomial 81, [49, 36, 85, 80, 61], ⟨268, true, (19149/200000)⟩⟩, ⟨.polynomial 101, [86, 47, 22, 65, 43], ⟨689, true, (178283/1000000)⟩⟩, ⟨.polynomial 82, [82, 66, 1, 32, 19], ⟨568, true, (91947/500000)⟩⟩, ⟨.polynomial 17, [85, 25, 5, 52, 84, 27, 64], ⟨127, true, (187803/1000000)⟩⟩, ⟨.polynomial 18, [85, 25, 37, 53, 7, 26, 65], ⟨279, true, (21123/125000)⟩⟩]
def state27 : List Endpoint := [⟨279, true, (21123/125000)⟩, ⟨127, true, (187803/1000000)⟩, ⟨568, true, (91947/500000)⟩, ⟨689, true, (178283/1000000)⟩, ⟨268, true, (19149/200000)⟩, ⟨467, true, (52523/500000)⟩, ⟨589, true, (179807/1000000)⟩, ⟨157, true, (20079/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 85, [78, 94, 27, 25, 45, 86, 59], ⟨37, true, (132797/500000)⟩⟩, ⟨.polynomial 19, [72, 95, 91, 88, 30, 24, 60], ⟨16, true, (226501/1000000)⟩⟩, ⟨.polynomial 20, [29, 10, 53, 96, 28, 88, 61], ⟨79, true, (104499/500000)⟩⟩, ⟨.polynomial 21, [22, 11, 80, 27, 21, 89, 65], ⟨479, true, (179389/1000000)⟩⟩, ⟨.polynomial 22, [74, 29, 82, 91, 21, 90, 63], ⟨137, true, (105563/500000)⟩⟩, ⟨.polynomial 23, [83, 13, 21, 91, 82, 90, 67], ⟨789, true, (212039/1000000)⟩⟩, ⟨.polynomial 24, [76, 14, 0, 93, 52, 92, 65], ⟨179, true, (163861/1000000)⟩⟩, ⟨.polynomial 102, [79, 56, 57, 93, 82, 8, 47], ⟨145, true, (64413/500000)⟩⟩]
def state28 : List Endpoint := [⟨145, true, (64413/500000)⟩, ⟨179, true, (163861/1000000)⟩, ⟨789, true, (212039/1000000)⟩, ⟨137, true, (105563/500000)⟩, ⟨479, true, (179389/1000000)⟩, ⟨79, true, (104499/500000)⟩, ⟨16, true, (226501/1000000)⟩, ⟨37, true, (132797/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 86, [93, 85, 14, 51, 16, 86, 66], ⟨357, true, (94779/500000)⟩⟩, ⟨.polynomial 87, [1, 86, 81, 28, 84, 4, 46], ⟨149, true, (40189/250000)⟩⟩, ⟨.polynomial 88, [84, 26, 80, 28, 25, 87, 66], ⟨478, true, (144707/1000000)⟩⟩, ⟨.polynomial 103, [106, 13, 99, 41, 44, 87, 70], ⟨46, true, (130073/1000000)⟩⟩, ⟨.polynomial 104, [107, 47, 104, 97, 46, 88, 78], ⟨247, true, (33857/250000)⟩⟩, ⟨.polynomial 28, [81, 42, 10, 84, 41, 83, 68], ⟨67, true, (34737/250000)⟩⟩, ⟨.polynomial 89, [82, 35, 14, 85, 34, 84, 69], ⟨267, true, (136539/1000000)⟩⟩, ⟨.polynomial 32, [100, 83, 21, 0, 23, 84, 73], ⟨567, true, (124981/1000000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (124981/1000000)⟩, ⟨267, true, (136539/1000000)⟩, ⟨67, true, (34737/250000)⟩, ⟨247, true, (33857/250000)⟩, ⟨46, true, (130073/1000000)⟩, ⟨478, true, (144707/1000000)⟩, ⟨149, true, (40189/250000)⟩, ⟨357, true, (94779/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨567, true, (124981/1000000)⟩, ⟨267, true, (136539/1000000)⟩, ⟨67, true, (34737/250000)⟩, ⟨247, true, (33857/250000)⟩, ⟨46, true, (130073/1000000)⟩, ⟨478, true, (144707/1000000)⟩, ⟨149, true, (40189/250000)⟩, ⟨357, true, (94779/500000)⟩, ⟨145, true, (64413/500000)⟩, ⟨179, true, (163861/1000000)⟩, ⟨789, true, (212039/1000000)⟩, ⟨137, true, (105563/500000)⟩, ⟨479, true, (179389/1000000)⟩, ⟨79, true, (104499/500000)⟩, ⟨16, true, (226501/1000000)⟩, ⟨37, true, (132797/500000)⟩, ⟨279, true, (21123/125000)⟩, ⟨127, true, (187803/1000000)⟩, ⟨568, true, (91947/500000)⟩, ⟨689, true, (178283/1000000)⟩, ⟨268, true, (19149/200000)⟩, ⟨467, true, (52523/500000)⟩, ⟨589, true, (179807/1000000)⟩, ⟨259, true, (219927/1000000)⟩, ⟨345, true, (6723/50000)⟩, ⟨59, true, (79519/500000)⟩, ⟨489, true, (142637/1000000)⟩, ⟨29, true, (101633/1000000)⟩, ⟨89, true, (178911/250000)⟩, ⟨78, true, (39931/125000)⟩, ⟨27, true, (111857/1000000)⟩, ⟨578, true, (251011/1000000)⟩, ⟨357, false, (364533/1000000)⟩, ⟨457, true, (155977/1000000)⟩, ⟨456, true, (38867/250000)⟩, ⟨237, true, (8953/40000)⟩, ⟨189, true, (45137/100000)⟩, ⟨145, false, (153/500)⟩, ⟨28, true, (21449/200000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 42, 43, 50, 51, 53, 55, 58, 59, 62, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [77, 10, 69, 28, 30, 22, 41], ⟨57, true, (35263/250000)⟩⟩, ⟨.polynomial 35, [71, 11, 18, 23, 70, 37, 42], ⟨157, true, (169551/1000000)⟩⟩, ⟨.polynomial 36, [77, 1, 35], ⟨45, true, (390029/1000000)⟩⟩, ⟨.polynomial 105, [7, 76, 59], ⟨48, true, (316073/1000000)⟩⟩, ⟨.polynomial 90, [79, 17, 16], ⟨49, true, (481387/1000000)⟩⟩, ⟨.polynomial 106, [4, 34, 36], ⟨58, true, (711511/1000000)⟩⟩, ⟨.polynomial 38, [20, 79, 60], ⟨18, true, (412501/1000000)⟩⟩, ⟨.polynomial 39, [9, 80, 59], ⟨78, true, (81237/250000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (81237/250000)⟩, ⟨18, true, (412501/1000000)⟩, ⟨58, true, (711511/1000000)⟩, ⟨49, true, (481387/1000000)⟩, ⟨48, true, (316073/1000000)⟩, ⟨45, true, (390029/1000000)⟩, ⟨157, true, (169551/1000000)⟩, ⟨57, true, (35263/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [10, 21, 59], ⟨69, true, (220473/500000)⟩⟩, ⟨.polynomial 91, [82, 56, 28], ⟨69, false, (151303/250000)⟩⟩, ⟨.polynomial 41, [23, 57, 20], ⟨78, false, (227729/500000)⟩⟩, ⟨.polynomial 41, [3, 24, 21], ⟨89, true, (149197/200000)⟩⟩, ⟨.polynomial 41, [4, 59, 22], ⟨79, false, (84877/250000)⟩⟩, ⟨.polynomial 42, [48, 82, 20], ⟨235, true, (506383/1000000)⟩⟩, ⟨.polynomial 47, [15, 34, 66], ⟨278, true, (81321/250000)⟩⟩, ⟨.polynomial 48, [16, 31, 66], ⟨269, true, (398523/1000000)⟩⟩]
def state31 : List Endpoint := [⟨269, true, (398523/1000000)⟩, ⟨278, true, (81321/250000)⟩, ⟨235, true, (506383/1000000)⟩, ⟨79, false, (84877/250000)⟩, ⟨89, true, (149197/200000)⟩, ⟨78, false, (227729/500000)⟩, ⟨69, false, (151303/250000)⟩, ⟨69, true, (220473/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 107, [1, 32, 26], ⟨289, true, (706307/1000000)⟩⟩, ⟨.polynomial 92, [83, 81, 38], ⟨347, true, (145523/500000)⟩⟩, ⟨.polynomial 108, [25, 29, 16], ⟨135, true, (114047/200000)⟩⟩, ⟨.polynomial 93, [76, 24, 72], ⟨148, true, (330707/1000000)⟩⟩, ⟨.polynomial 94, [73, 29, 30], ⟨189, true, (4689/10000)⟩⟩, ⟨.polynomial 52, [82, 10], ⟨38, true, (4837/31250)⟩⟩, ⟨.polynomial 53, [83, 54], ⟨358, true, (179581/1000000)⟩⟩, ⟨.polynomial 56, [31], ⟨134, false, (435587/500000)⟩⟩]
def state32 : List Endpoint := [⟨134, false, (435587/500000)⟩, ⟨358, true, (179581/1000000)⟩, ⟨38, true, (4837/31250)⟩, ⟨189, true, (4689/10000)⟩, ⟨148, true, (330707/1000000)⟩, ⟨135, true, (114047/200000)⟩, ⟨347, true, (145523/500000)⟩, ⟨289, true, (706307/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 109, [48], ⟨135, false, (43277/50000)⟩⟩, ⟨.polynomial 109, [6], ⟨345, false, (85953/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 57, 18, 25, 105, 12, 98], ⟨237, true, (15391/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [17, 78, 40, 29, 24, 61, 85], ⟨457, true, (32043/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [18, 79, 41, 30, 22, 46, 50], ⟨578, true, (131461/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [18, 81, 102, 31, 16, 76], ⟨69, false, (146969/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [19, 82, 103, 32, 27, 2, 89], ⟨456, true, (1339/8000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [20, 83, 104, 33, 27, 36], ⟨468, true, (47043/500000)⟩⟩]
def state33 : List Endpoint := [⟨468, true, (47043/500000)⟩, ⟨456, true, (1339/8000)⟩, ⟨69, false, (146969/250000)⟩, ⟨578, true, (131461/500000)⟩, ⟨457, true, (32043/200000)⟩, ⟨237, true, (15391/62500)⟩, ⟨345, false, (85953/200000)⟩, ⟨135, false, (43277/50000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,9, false⟩, [21, 84, 105, 34, 27, 44, 58], ⟨469, true, (21931/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [22, 85, 106, 35, 27, 4], ⟨568, true, (198969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [23, 86, 107, 36, 22, 44], ⟨689, true, (97809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [82, 0, 26, 108, 73, 18], ⟨268, true, (98877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [83, 1, 27, 109, 63, 77], ⟨269, false, (282597/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [84, 47, 50, 29, 64, 78], ⟨279, false, (314921/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [85, 48, 51, 30, 35, 97, 96], ⟨457, true, (20607/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [82, 96, 56, 42, 62, 97, 94], ⟨579, true, (106467/1000000)⟩⟩]
def state34 : List Endpoint := [⟨579, true, (106467/1000000)⟩, ⟨457, true, (20607/125000)⟩, ⟨279, false, (314921/1000000)⟩, ⟨269, false, (282597/500000)⟩, ⟨268, true, (98877/1000000)⟩, ⟨689, true, (97809/500000)⟩, ⟨568, true, (198969/1000000)⟩, ⟨469, true, (21931/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨579, true, (106467/1000000)⟩, ⟨457, true, (20607/125000)⟩, ⟨279, false, (314921/1000000)⟩, ⟨269, false, (282597/500000)⟩, ⟨268, true, (98877/1000000)⟩, ⟨689, true, (97809/500000)⟩, ⟨568, true, (198969/1000000)⟩, ⟨469, true, (21931/100000)⟩, ⟨468, true, (47043/500000)⟩, ⟨456, true, (1339/8000)⟩, ⟨69, false, (146969/250000)⟩, ⟨578, true, (131461/500000)⟩, ⟨237, true, (15391/62500)⟩, ⟨345, false, (85953/200000)⟩, ⟨135, false, (43277/50000)⟩, ⟨134, false, (435587/500000)⟩, ⟨358, true, (179581/1000000)⟩, ⟨38, true, (4837/31250)⟩, ⟨189, true, (4689/10000)⟩, ⟨148, true, (330707/1000000)⟩, ⟨347, true, (145523/500000)⟩, ⟨269, true, (398523/1000000)⟩, ⟨278, true, (81321/250000)⟩, ⟨78, false, (227729/500000)⟩, ⟨78, true, (81237/250000)⟩, ⟨18, true, (412501/1000000)⟩, ⟨49, true, (481387/1000000)⟩, ⟨157, true, (169551/1000000)⟩, ⟨57, true, (35263/250000)⟩, ⟨567, true, (124981/1000000)⟩, ⟨267, true, (136539/1000000)⟩, ⟨247, true, (33857/250000)⟩, ⟨46, true, (130073/1000000)⟩, ⟨149, true, (40189/250000)⟩, ⟨357, true, (94779/500000)⟩, ⟨789, true, (212039/1000000)⟩, ⟨137, true, (105563/500000)⟩, ⟨79, true, (104499/500000)⟩, ⟨37, true, (132797/500000)⟩, ⟨279, true, (21123/125000)⟩, ⟨467, true, (52523/500000)⟩, ⟨589, true, (179807/1000000)⟩, ⟨59, true, (79519/500000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 29, 32, 33, 35, 38, 39, 40, 41, 43, 44, 46, 47, 50, 51, 53, 55, 56, 61, 62, 65, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [47, 11, 22, 72, 50, 13, 68], ⟨347, false, (484477/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,5, true⟩, [48, 12, 23, 73, 50, 17], ⟨357, false, (3513/10000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [49, 13, 24, 74, 50, 47], ⟨378, false, (376061/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [6, 58, 42, 33, 74, 9, 44], ⟨578, true, (4221/15625)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [50, 9, 25, 8, 83, 29, 81], ⟨16, true, (23827/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [20, 65, 41, 25, 87, 86, 84], ⟨27, true, (112709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [5, 46, 73, 75, 88, 87, 0], ⟨26, true, (56197/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [6, 47, 74, 76, 77, 43], ⟨136, true, (173747/1000000)⟩⟩]
def state35 : List Endpoint := [⟨136, true, (173747/1000000)⟩, ⟨26, true, (56197/500000)⟩, ⟨27, true, (112709/1000000)⟩, ⟨16, true, (23827/100000)⟩, ⟨578, true, (4221/15625)⟩, ⟨378, false, (376061/1000000)⟩, ⟨357, false, (3513/10000)⟩, ⟨347, false, (484477/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [22, 35, 44, 42, 90, 88, 87], ⟨27, true, (112837/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [23, 36, 45, 43, 77, 71, 28], ⟨478, true, (145059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [7, 66, 76, 77, 48, 34], ⟨67, true, (146041/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [8, 67, 77, 78, 23, 33], ⟨267, true, (70671/500000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 4,7, false⟩, [9, 68, 78, 79, 32, 2], ⟨467, true, (13481/125000)⟩⟩, ⟨.polynomial 57, [91, 41, 14], ⟨45, true, (99727/250000)⟩⟩, ⟨.polynomial 110, [46, 90, 22], ⟨48, true, (317159/1000000)⟩⟩, ⟨.polynomial 95, [43, 39, 11], ⟨58, true, (46009/62500)⟩⟩]
def state36 : List Endpoint := [⟨58, true, (46009/62500)⟩, ⟨48, true, (317159/1000000)⟩, ⟨45, true, (99727/250000)⟩, ⟨467, true, (13481/125000)⟩, ⟨267, true, (70671/500000)⟩, ⟨67, true, (146041/1000000)⟩, ⟨478, true, (145059/1000000)⟩, ⟨27, true, (112837/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [11, 92, 74], ⟨18, true, (42427/100000)⟩⟩, ⟨.polynomial 59, [6, 54, 72], ⟨69, true, (448039/1000000)⟩⟩, ⟨.polynomial 60, [7, 94, 74], ⟨78, true, (332041/1000000)⟩⟩, ⟨.polynomial 111, [70, 95, 1], ⟨689, false, (10483/31250)⟩⟩, ⟨.polynomial 96, [1, 57, 55], ⟨89, true, (376539/500000)⟩⟩, ⟨.polynomial 62, [33, 93, 55], ⟨235, true, (264407/500000)⟩⟩, ⟨.polynomial 64, [53, 94, 23], ⟨245, true, (98321/250000)⟩⟩, ⟨.polynomial 65, [95, 11, 52], ⟨256, true, (359323/1000000)⟩⟩]
def state37 : List Endpoint := [⟨256, true, (359323/1000000)⟩, ⟨245, true, (98321/250000)⟩, ⟨235, true, (264407/500000)⟩, ⟨89, true, (376539/500000)⟩, ⟨689, false, (10483/31250)⟩, ⟨78, true, (332041/1000000)⟩, ⟨69, true, (448039/1000000)⟩, ⟨18, true, (42427/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 67, [12, 63, 79], ⟨269, true, (201663/500000)⟩⟩, ⟨.polynomial 68, [13, 29, 81], ⟨278, true, (333219/1000000)⟩⟩, ⟨.polynomial 69, [95, 93, 13], ⟨347, true, (36731/125000)⟩⟩, ⟨.polynomial 70, [96, 92, 34], ⟨349, true, (40531/100000)⟩⟩, ⟨.polynomial 71, [20, 94, 86], ⟨138, true, (359747/1000000)⟩⟩, ⟨.polynomial 72, [95, 94, 34], ⟨389, true, (190809/500000)⟩⟩, ⟨.polynomial 73, [90, 20, 87], ⟨148, true, (331059/1000000)⟩⟩, ⟨.polynomial 74, [58, 27, 88], ⟨158, true, (106539/200000)⟩⟩]
def state38 : List Endpoint := [⟨158, true, (106539/200000)⟩, ⟨148, true, (331059/1000000)⟩, ⟨389, true, (190809/500000)⟩, ⟨138, true, (359747/1000000)⟩, ⟨349, true, (40531/100000)⟩, ⟨347, true, (36731/125000)⟩, ⟨278, true, (333219/1000000)⟩, ⟨269, true, (201663/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨158, true, (106539/200000)⟩, ⟨148, true, (331059/1000000)⟩, ⟨389, true, (190809/500000)⟩, ⟨138, true, (359747/1000000)⟩, ⟨349, true, (40531/100000)⟩, ⟨347, true, (36731/125000)⟩, ⟨278, true, (333219/1000000)⟩, ⟨269, true, (201663/500000)⟩, ⟨256, true, (359323/1000000)⟩, ⟨245, true, (98321/250000)⟩, ⟨235, true, (264407/500000)⟩, ⟨89, true, (376539/500000)⟩, ⟨689, false, (10483/31250)⟩, ⟨78, true, (332041/1000000)⟩, ⟨69, true, (448039/1000000)⟩, ⟨18, true, (42427/100000)⟩, ⟨58, true, (46009/62500)⟩, ⟨48, true, (317159/1000000)⟩, ⟨45, true, (99727/250000)⟩, ⟨478, true, (145059/1000000)⟩, ⟨27, true, (112837/1000000)⟩, ⟨26, true, (56197/500000)⟩, ⟨578, true, (4221/15625)⟩, ⟨378, false, (376061/1000000)⟩, ⟨357, false, (3513/10000)⟩, ⟨579, true, (106467/1000000)⟩, ⟨457, true, (20607/125000)⟩, ⟨279, false, (314921/1000000)⟩, ⟨689, true, (97809/500000)⟩, ⟨456, true, (1339/8000)⟩, ⟨69, false, (146969/250000)⟩, ⟨237, true, (15391/62500)⟩, ⟨38, true, (4837/31250)⟩, ⟨189, true, (4689/10000)⟩, ⟨78, false, (227729/500000)⟩, ⟨49, true, (481387/1000000)⟩, ⟨247, true, (33857/250000)⟩, ⟨149, true, (40189/250000)⟩, ⟨789, true, (212039/1000000)⟩, ⟨59, true, (79519/500000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨258, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 28, 29, 30, 32, 33, 34, 37, 41, 42, 44, 49, 50, 55, 58, 63, 65, 67, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 112, [78, 16, 76, 32, 51], ⟨28, true, (108893/1000000)⟩⟩, ⟨.polynomial 97, [76, 12, 0, 74, 50], ⟨29, true, (5323/50000)⟩⟩, ⟨.polynomial 76, [18, 75, 41, 17, 50], ⟨15, true, (155091/1000000)⟩⟩, ⟨.polynomial 98, [62, 40, 61, 4, 43], ⟨489, true, (149473/1000000)⟩⟩, ⟨.polynomial 78, [22, 60, 1, 62, 44], ⟨59, true, (42093/250000)⟩⟩, ⟨.polynomial 8, [14, 61, 74, 63, 45], ⟨259, true, (223967/1000000)⟩⟩, ⟨.polynomial 100, [75, 28, 74, 6, 50], ⟨157, true, (172433/1000000)⟩⟩, ⟨.polynomial 79, [66, 63, 65, 7, 47], ⟨589, true, (95081/500000)⟩⟩]
def state39 : List Endpoint := [⟨589, true, (95081/500000)⟩, ⟨157, true, (172433/1000000)⟩, ⟨259, true, (223967/1000000)⟩, ⟨59, true, (42093/250000)⟩, ⟨489, true, (149473/1000000)⟩, ⟨15, true, (155091/1000000)⟩, ⟨29, true, (5323/50000)⟩, ⟨28, true, (108893/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 113, [29, 36, 80, 15, 38], ⟨268, true, (25301/250000)⟩⟩, ⟨.polynomial 114, [81, 61, 23, 62, 21], ⟨67, true, (74997/500000)⟩⟩, ⟨.polynomial 115, [41, 63, 16, 73, 33], ⟨267, true, (17913/125000)⟩⟩, ⟨.polynomial 116, [28, 64, 83, 30, 45], ⟨468, true, (4719/50000)⟩⟩, ⟨.polynomial 117, [28, 65, 84, 34, 46], ⟨568, true, (102737/500000)⟩⟩, ⟨.polynomial 101, [85, 51, 24, 66, 47], ⟨689, true, (197067/1000000)⟩⟩, ⟨.polynomial 17, [83, 27, 7, 13, 82, 29, 64], ⟨127, true, (9831/50000)⟩⟩, ⟨.polynomial 18, [83, 26, 40, 14, 9, 28, 65], ⟨279, true, (177977/1000000)⟩⟩]
def state40 : List Endpoint := [⟨279, true, (177977/1000000)⟩, ⟨127, true, (9831/50000)⟩, ⟨689, true, (197067/1000000)⟩, ⟨568, true, (102737/500000)⟩, ⟨468, true, (4719/50000)⟩, ⟨267, true, (17913/125000)⟩, ⟨67, true, (74997/500000)⟩, ⟨268, true, (25301/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 85, [77, 92, 29, 26, 48, 84, 60], ⟨37, true, (289/1000)⟩⟩, ⟨.polynomial 19, [72, 93, 89, 86, 32, 25, 61], ⟨16, true, (121489/500000)⟩⟩, ⟨.polynomial 20, [31, 12, 56, 94, 29, 86, 62], ⟨79, true, (109829/500000)⟩⟩, ⟨.polynomial 21, [24, 13, 79, 28, 23, 87, 65], ⟨479, true, (93017/500000)⟩⟩, ⟨.polynomial 22, [74, 30, 81, 89, 23, 88, 64], ⟨137, true, (216201/1000000)⟩⟩, ⟨.polynomial 23, [82, 15, 23, 89, 81, 88, 67], ⟨789, true, (26979/125000)⟩⟩, ⟨.polynomial 102, [78, 58, 59, 90, 80, 7, 49], ⟨145, true, (145531/1000000)⟩⟩, ⟨.polynomial 86, [90, 83, 15, 54, 17, 84, 66], ⟨357, true, (39671/200000)⟩⟩]
def state41 : List Endpoint := [⟨357, true, (39671/200000)⟩, ⟨145, true, (145531/1000000)⟩, ⟨789, true, (26979/125000)⟩, ⟨137, true, (216201/1000000)⟩, ⟨479, true, (93017/500000)⟩, ⟨79, true, (109829/500000)⟩, ⟨16, true, (121489/500000)⟩, ⟨37, true, (289/1000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 87, [1, 84, 80, 29, 82, 3, 48], ⟨149, true, (10847/62500)⟩⟩, ⟨.polynomial 88, [82, 27, 79, 29, 26, 85, 66], ⟨478, true, (30137/200000)⟩⟩, ⟨.polynomial 103, [103, 13, 96, 42, 47, 85, 70], ⟨46, true, (138957/1000000)⟩⟩, ⟨.polynomial 104, [104, 49, 101, 94, 47, 86, 77], ⟨247, true, (69669/500000)⟩⟩, ⟨.polynomial 118, [45, 80, 24, 18, 63, 81, 76], ⟨467, true, (27577/250000)⟩⟩, ⟨.polynomial 119, [45, 81, 21, 19, 24, 82, 77], ⟨567, true, (25703/200000)⟩⟩, ⟨.polynomial 34, [106, 8, 98, 41, 50, 22, 73], ⟨57, true, (9207/62500)⟩⟩, ⟨.polynomial 35, [100, 9, 16, 23, 99, 64, 74], ⟨157, true, (17703/100000)⟩⟩]
def state42 : List Endpoint := [⟨157, true, (17703/100000)⟩, ⟨57, true, (9207/62500)⟩, ⟨567, true, (25703/200000)⟩, ⟨467, true, (27577/250000)⟩, ⟨247, true, (69669/500000)⟩, ⟨46, true, (138957/1000000)⟩, ⟨478, true, (30137/200000)⟩, ⟨149, true, (10847/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨157, true, (17703/100000)⟩, ⟨57, true, (9207/62500)⟩, ⟨567, true, (25703/200000)⟩, ⟨467, true, (27577/250000)⟩, ⟨247, true, (69669/500000)⟩, ⟨46, true, (138957/1000000)⟩, ⟨478, true, (30137/200000)⟩, ⟨149, true, (10847/62500)⟩, ⟨357, true, (39671/200000)⟩, ⟨145, true, (145531/1000000)⟩, ⟨789, true, (26979/125000)⟩, ⟨137, true, (216201/1000000)⟩, ⟨479, true, (93017/500000)⟩, ⟨79, true, (109829/500000)⟩, ⟨16, true, (121489/500000)⟩, ⟨37, true, (289/1000)⟩, ⟨279, true, (177977/1000000)⟩, ⟨689, true, (197067/1000000)⟩, ⟨568, true, (102737/500000)⟩, ⟨468, true, (4719/50000)⟩, ⟨267, true, (17913/125000)⟩, ⟨67, true, (74997/500000)⟩, ⟨268, true, (25301/250000)⟩, ⟨589, true, (95081/500000)⟩, ⟨259, true, (223967/1000000)⟩, ⟨59, true, (42093/250000)⟩, ⟨29, true, (5323/50000)⟩, ⟨28, true, (108893/1000000)⟩, ⟨278, true, (333219/1000000)⟩, ⟨78, true, (332041/1000000)⟩, ⟨578, true, (4221/15625)⟩, ⟨457, true, (20607/125000)⟩, ⟨456, true, (1339/8000)⟩, ⟨237, true, (15391/62500)⟩, ⟨145, false, (153/500)⟩, ⟨358, false, (232507/500000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨238, false, (43943823/125500000)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 31, 38, 45, 54, 58, 61, 63, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 36, [63, 1, 31], ⟨45, true, (25323/62500)⟩⟩, ⟨.polynomial 105, [6, 62, 20], ⟨48, true, (326337/1000000)⟩⟩, ⟨.polynomial 90, [65, 15, 14], ⟨49, true, (124673/250000)⟩⟩, ⟨.polynomial 106, [4, 32, 33], ⟨58, true, (749497/1000000)⟩⟩, ⟨.polynomial 38, [18, 65, 51], ⟨18, true, (214489/500000)⟩⟩, ⟨.polynomial 39, [26, 66, 50], ⟨78, true, (167997/500000)⟩⟩, ⟨.polynomial 40, [27, 19, 50], ⟨69, true, (115663/250000)⟩⟩, ⟨.polynomial 91, [68, 47, 24], ⟨69, false, (146607/250000)⟩⟩]
def state43 : List Endpoint := [⟨69, false, (146607/250000)⟩, ⟨69, true, (115663/250000)⟩, ⟨78, true, (167997/500000)⟩, ⟨18, true, (214489/500000)⟩, ⟨58, true, (749497/1000000)⟩, ⟨49, true, (124673/250000)⟩, ⟨48, true, (326337/1000000)⟩, ⟨45, true, (25323/62500)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 41, [21, 48, 18], ⟨78, false, (88201/200000)⟩⟩, ⟨.polynomial 41, [3, 22, 19], ⟨89, true, (192871/250000)⟩⟩, ⟨.polynomial 41, [4, 50, 20], ⟨79, false, (324669/1000000)⟩⟩, ⟨.polynomial 42, [44, 69, 19], ⟨235, true, (537611/1000000)⟩⟩, ⟨.polynomial 44, [16, 70, 43], ⟨245, true, (198597/500000)⟩⟩, ⟨.polynomial 120, [71, 41, 43], ⟨258, true, (696363/1000000)⟩⟩, ⟨.polynomial 47, [34, 36, 59], ⟨278, true, (84377/250000)⟩⟩, ⟨.polynomial 48, [35, 31, 59], ⟨269, true, (414281/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (414281/1000000)⟩, ⟨278, true, (84377/250000)⟩, ⟨258, true, (696363/1000000)⟩, ⟨245, true, (198597/500000)⟩, ⟨235, true, (537611/1000000)⟩, ⟨79, false, (324669/1000000)⟩, ⟨89, true, (192871/250000)⟩, ⟨78, false, (88201/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 107, [1, 32, 26], ⟨289, true, (731317/1000000)⟩⟩, ⟨.polynomial 92, [73, 71, 20], ⟨347, true, (74077/250000)⟩⟩, ⟨.polynomial 108, [26, 29, 18], ⟨135, true, (295793/500000)⟩⟩, ⟨.polynomial 51, [19, 49, 65], ⟨158, true, (270087/500000)⟩⟩, ⟨.polynomial 52, [72, 11], ⟨38, true, (6349/40000)⟩⟩, ⟨.polynomial 56, [30], ⟨134, false, (854469/1000000)⟩⟩, ⟨.polynomial 109, [3], ⟨345, false, (204207/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 53, 17, 24, 90, 11, 83], ⟨237, true, (65859/250000)⟩⟩]
def state45 : List Endpoint := [⟨237, true, (65859/250000)⟩, ⟨345, false, (204207/500000)⟩, ⟨134, false, (854469/1000000)⟩, ⟨38, true, (6349/40000)⟩, ⟨158, true, (270087/500000)⟩, ⟨135, true, (295793/500000)⟩, ⟨347, true, (74077/250000)⟩, ⟨289, true, (731317/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [16, 68, 37, 45, 23, 56, 74], ⟨457, true, (42591/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [17, 69, 38, 46, 21, 43, 48], ⟨578, true, (1423/5000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, false⟩, [17, 71, 87, 47, 15, 66], ⟨69, false, (71911/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [18, 72, 88, 48, 26, 2, 78], ⟨456, true, (35029/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,8, true⟩, [19, 73, 89, 49, 26, 34], ⟨468, true, (20119/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [20, 74, 90, 50, 25, 3], ⟨568, true, (27259/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [21, 75, 91, 51, 20, 40], ⟨689, true, (208207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,5, false⟩, [71, 0, 24, 92, 96, 68, 55], ⟨256, false, (476757/1000000)⟩⟩]
def state46 : List Endpoint := [⟨256, false, (476757/1000000)⟩, ⟨689, true, (208207/1000000)⟩, ⟨568, true, (27259/125000)⟩, ⟨468, true, (20119/200000)⟩, ⟨456, true, (35029/200000)⟩, ⟨69, false, (71911/125000)⟩, ⟨578, true, (1423/5000)⟩, ⟨457, true, (42591/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [72, 1, 25, 93, 59, 15], ⟨268, true, (103463/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [73, 2, 26, 94, 59, 69], ⟨269, false, (274999/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 2,9, false⟩, [74, 44, 47, 28, 60, 70], ⟨279, false, (298453/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,8, true⟩, [72, 9, 20, 93, 62, 77], ⟨78, false, (438119/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,4, true⟩, [73, 10, 21, 94, 75, 13, 91], ⟨347, false, (472341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 3,8, true⟩, [74, 11, 22, 95, 75, 72], ⟨378, false, (74609/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 5,1, false⟩, [75, 12, 23, 96, 97, 18], ⟨157, true, (179291/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [5, 83, 55, 59, 26, 11, 89], ⟨457, true, (85509/500000)⟩⟩]
def state47 : List Endpoint := [⟨457, true, (85509/500000)⟩, ⟨157, true, (179291/1000000)⟩, ⟨378, false, (74609/200000)⟩, ⟨347, false, (472341/1000000)⟩, ⟨78, false, (438119/1000000)⟩, ⟨279, false, (298453/1000000)⟩, ⟨269, false, (274999/500000)⟩, ⟨268, true, (103463/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨457, true, (85509/500000)⟩, ⟨157, true, (179291/1000000)⟩, ⟨378, false, (74609/200000)⟩, ⟨347, false, (472341/1000000)⟩, ⟨78, false, (438119/1000000)⟩, ⟨279, false, (298453/1000000)⟩, ⟨269, false, (274999/500000)⟩, ⟨268, true, (103463/1000000)⟩, ⟨256, false, (476757/1000000)⟩, ⟨689, true, (208207/1000000)⟩, ⟨568, true, (27259/125000)⟩, ⟨468, true, (20119/200000)⟩, ⟨456, true, (35029/200000)⟩, ⟨69, false, (71911/125000)⟩, ⟨237, true, (65859/250000)⟩, ⟨134, false, (854469/1000000)⟩, ⟨38, true, (6349/40000)⟩, ⟨347, true, (74077/250000)⟩, ⟨269, true, (414281/1000000)⟩, ⟨278, true, (84377/250000)⟩, ⟨258, true, (696363/1000000)⟩, ⟨78, true, (167997/500000)⟩, ⟨18, true, (214489/500000)⟩, ⟨49, true, (124673/250000)⟩, ⟨57, true, (9207/62500)⟩, ⟨567, true, (25703/200000)⟩, ⟨467, true, (27577/250000)⟩, ⟨247, true, (69669/500000)⟩, ⟨46, true, (138957/1000000)⟩, ⟨149, true, (10847/62500)⟩, ⟨357, true, (39671/200000)⟩, ⟨789, true, (26979/125000)⟩, ⟨137, true, (216201/1000000)⟩, ⟨79, true, (109829/500000)⟩, ⟨37, true, (289/1000)⟩, ⟨279, true, (177977/1000000)⟩, ⟨267, true, (17913/125000)⟩, ⟨589, true, (95081/500000)⟩, ⟨59, true, (42093/250000)⟩, ⟨145, false, (153/500)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 22, 24, 25, 26, 34, 35, 37, 41, 42, 43, 44, 45, 47, 48, 50, 51, 53, 55, 56, 60, 63, 65, 74, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [6, 46, 35, 36, 20, 10, 37], ⟨578, true, (284787/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [41, 10, 19, 8, 65, 23, 63], ⟨16, true, (125901/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [17, 53, 34, 19, 69, 68, 66], ⟨27, true, (113577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [6, 29, 59, 60, 70, 69, 0], ⟨26, true, (113063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [7, 30, 60, 61, 62, 36], ⟨136, true, (17921/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,7, true⟩, [7, 52, 60, 61, 39, 26], ⟨67, true, (15581/100000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 2,7, true⟩, [8, 53, 61, 62, 20, 25], ⟨267, true, (29963/200000)⟩⟩, ⟨.polynomial 57, [70, 31, 7], ⟨45, true, (41133/100000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (41133/100000)⟩, ⟨267, true, (29963/200000)⟩, ⟨67, true, (15581/100000)⟩, ⟨136, true, (17921/100000)⟩, ⟨26, true, (113063/1000000)⟩, ⟨27, true, (113577/1000000)⟩, ⟨16, true, (125901/500000)⟩, ⟨578, true, (284787/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 110, [36, 69, 19], ⟨48, true, (41569/125000)⟩⟩, ⟨.polynomial 95, [33, 30, 8], ⟨58, true, (768093/1000000)⟩⟩, ⟨.polynomial 58, [8, 71, 59], ⟨18, true, (218901/500000)⟩⟩, ⟨.polynomial 59, [5, 44, 57], ⟨69, true, (117117/250000)⟩⟩, ⟨.polynomial 60, [6, 73, 59], ⟨78, true, (34181/100000)⟩⟩, ⟨.polynomial 111, [55, 74, 1], ⟨689, false, (315027/1000000)⟩⟩, ⟨.polynomial 96, [1, 47, 45], ⟨89, true, (7773/10000)⟩⟩, ⟨.polynomial 62, [29, 74, 45], ⟨235, true, (554791/1000000)⟩⟩]
def state49 : List Endpoint := [⟨235, true, (554791/1000000)⟩, ⟨89, true, (7773/10000)⟩, ⟨689, false, (315027/1000000)⟩, ⟨78, true, (34181/100000)⟩, ⟨69, true, (117117/250000)⟩, ⟨18, true, (218901/500000)⟩, ⟨58, true, (768093/1000000)⟩, ⟨48, true, (41569/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 64, [43, 75, 16], ⟨245, true, (100839/250000)⟩⟩, ⟨.polynomial 65, [76, 10, 42], ⟨256, true, (37133/100000)⟩⟩, ⟨.polynomial 0, [77, 37, 17], ⟨258, true, (143059/200000)⟩⟩, ⟨.polynomial 67, [12, 54, 65], ⟨269, true, (52599/125000)⟩⟩, ⟨.polynomial 68, [13, 27, 67], ⟨278, true, (173139/500000)⟩⟩, ⟨.polynomial 71, [16, 76, 70], ⟨138, true, (36521/100000)⟩⟩, ⟨.polynomial 74, [23, 21, 70], ⟨158, true, (278539/500000)⟩⟩, ⟨.polynomial 112, [90, 13, 88, 39, 68], ⟨28, true, (113067/1000000)⟩⟩]
def state50 : List Endpoint := [⟨28, true, (113067/1000000)⟩, ⟨158, true, (278539/500000)⟩, ⟨138, true, (36521/100000)⟩, ⟨278, true, (173139/500000)⟩, ⟨269, true, (52599/125000)⟩, ⟨258, true, (143059/200000)⟩, ⟨256, true, (37133/100000)⟩, ⟨245, true, (100839/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨28, true, (113067/1000000)⟩, ⟨158, true, (278539/500000)⟩, ⟨138, true, (36521/100000)⟩, ⟨278, true, (173139/500000)⟩, ⟨269, true, (52599/125000)⟩, ⟨258, true, (143059/200000)⟩, ⟨256, true, (37133/100000)⟩, ⟨245, true, (100839/250000)⟩, ⟨235, true, (554791/1000000)⟩, ⟨89, true, (7773/10000)⟩, ⟨689, false, (315027/1000000)⟩, ⟨78, true, (34181/100000)⟩, ⟨69, true, (117117/250000)⟩, ⟨18, true, (218901/500000)⟩, ⟨58, true, (768093/1000000)⟩, ⟨48, true, (41569/125000)⟩, ⟨45, true, (41133/100000)⟩, ⟨26, true, (113063/1000000)⟩, ⟨27, true, (113577/1000000)⟩, ⟨578, true, (284787/1000000)⟩, ⟨457, true, (85509/500000)⟩, ⟨78, false, (438119/1000000)⟩, ⟨279, false, (298453/1000000)⟩, ⟨256, false, (476757/1000000)⟩, ⟨689, true, (208207/1000000)⟩, ⟨456, true, (35029/200000)⟩, ⟨69, false, (71911/125000)⟩, ⟨49, true, (124673/250000)⟩, ⟨247, true, (69669/500000)⟩, ⟨149, true, (10847/62500)⟩, ⟨789, true, (26979/125000)⟩, ⟨59, true, (42093/250000)⟩, ⟨145, false, (153/500)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 23, 24, 28, 29, 32, 33, 36, 37, 47, 51, 53, 55, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 97, [54, 9, 0, 52, 36], ⟨29, true, (109967/1000000)⟩⟩, ⟨.polynomial 76, [15, 53, 32, 14, 36], ⟨15, true, (82799/500000)⟩⟩, ⟨.polynomial 78, [18, 44, 0, 46, 34], ⟨59, true, (8767/50000)⟩⟩, ⟨.polynomial 8, [10, 45, 53, 47, 35], ⟨259, true, (56757/250000)⟩⟩, ⟨.polynomial 100, [54, 23, 53, 5, 38], ⟨157, true, (181273/1000000)⟩⟩, ⟨.polynomial 121, [25, 47, 49, 0, 37], ⟨579, true, (26767/250000)⟩⟩, ⟨.polynomial 79, [51, 48, 50, 7, 38], ⟨589, true, (49393/250000)⟩⟩, ⟨.polynomial 113, [24, 31, 58, 11, 33], ⟨268, true, (108943/1000000)⟩⟩]
def state51 : List Endpoint := [⟨268, true, (108943/1000000)⟩, ⟨589, true, (49393/250000)⟩, ⟨579, true, (26767/250000)⟩, ⟨157, true, (181273/1000000)⟩, ⟨259, true, (56757/250000)⟩, ⟨59, true, (8767/50000)⟩, ⟨15, true, (82799/500000)⟩, ⟨29, true, (109967/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 114, [59, 46, 20, 47, 18], ⟨67, true, (20719/125000)⟩⟩, ⟨.polynomial 122, [1, 47, 13, 48, 19], ⟨267, true, (4887/31250)⟩⟩, ⟨.polynomial 123, [25, 3, 19, 55, 47], ⟨489, true, (39359/250000)⟩⟩, ⟨.polynomial 117, [25, 50, 62, 30, 32], ⟨568, true, (44699/200000)⟩⟩, ⟨.polynomial 101, [63, 42, 21, 51, 33], ⟨689, true, (210813/1000000)⟩⟩, ⟨.polynomial 17, [63, 24, 8, 13, 62, 26, 50], ⟨127, true, (25481/125000)⟩⟩, ⟨.polynomial 18, [63, 23, 8, 14, 10, 25, 51], ⟨279, true, (184821/1000000)⟩⟩, ⟨.polynomial 19, [56, 70, 66, 65, 28, 21, 49], ⟨16, true, (127617/500000)⟩⟩]
def state52 : List Endpoint := [⟨16, true, (127617/500000)⟩, ⟨279, true, (184821/1000000)⟩, ⟨127, true, (25481/125000)⟩, ⟨689, true, (210813/1000000)⟩, ⟨568, true, (44699/200000)⟩, ⟨489, true, (39359/250000)⟩, ⟨267, true, (4887/31250)⟩, ⟨67, true, (20719/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 20, [27, 12, 46, 71, 25, 65, 50], ⟨79, true, (7097/31250)⟩⟩, ⟨.polynomial 22, [57, 25, 63, 67, 19, 66, 51], ⟨137, true, (219743/1000000)⟩⟩, ⟨.polynomial 124, [57, 14, 5, 67, 56, 23, 41], ⟨789, true, (224939/1000000)⟩⟩, ⟨.polynomial 102, [61, 47, 48, 68, 63, 5, 41], ⟨145, true, (161019/1000000)⟩⟩, ⟨.polynomial 104, [76, 39, 73, 25, 38, 65, 57], ⟨247, true, (36147/250000)⟩⟩, ⟨.polynomial 118, [36, 59, 10, 12, 48, 60, 56], ⟨467, true, (117971/1000000)⟩⟩, ⟨.polynomial 119, [36, 60, 15, 13, 19, 61, 57], ⟨567, true, (17183/125000)⟩⟩, ⟨.polynomial 34, [78, 4, 72, 32, 41, 16, 56], ⟨57, true, (76407/500000)⟩⟩]
def state53 : List Endpoint := [⟨57, true, (76407/500000)⟩, ⟨567, true, (17183/125000)⟩, ⟨467, true, (117971/1000000)⟩, ⟨247, true, (36147/250000)⟩, ⟨145, true, (161019/1000000)⟩, ⟨789, true, (224939/1000000)⟩, ⟨137, true, (219743/1000000)⟩, ⟨79, true, (7097/31250)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨57, true, (76407/500000)⟩, ⟨567, true, (17183/125000)⟩, ⟨467, true, (117971/1000000)⟩, ⟨247, true, (36147/250000)⟩, ⟨145, true, (161019/1000000)⟩, ⟨789, true, (224939/1000000)⟩, ⟨137, true, (219743/1000000)⟩, ⟨79, true, (7097/31250)⟩, ⟨16, true, (127617/500000)⟩, ⟨279, true, (184821/1000000)⟩, ⟨689, true, (210813/1000000)⟩, ⟨568, true, (44699/200000)⟩, ⟨267, true, (4887/31250)⟩, ⟨67, true, (20719/125000)⟩, ⟨268, true, (108943/1000000)⟩, ⟨589, true, (49393/250000)⟩, ⟨259, true, (56757/250000)⟩, ⟨59, true, (8767/50000)⟩, ⟨15, true, (82799/500000)⟩, ⟨29, true, (109967/1000000)⟩, ⟨28, true, (113067/1000000)⟩, ⟨278, true, (173139/500000)⟩, ⟨78, true, (34181/100000)⟩, ⟨26, true, (113063/1000000)⟩, ⟨578, true, (284787/1000000)⟩, ⟨457, true, (85509/500000)⟩, ⟨456, true, (35029/200000)⟩, ⟨145, false, (153/500)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩, ⟨24, true, (5491363033/31500500000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 27, 35, 41, 43, 44, 49, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 36, [45, 0, 25], ⟨45, true, (6513/15625)⟩⟩, ⟨.polynomial 106, [1, 23, 25], ⟨58, true, (779411/1000000)⟩⟩, ⟨.polynomial 38, [10, 45, 36], ⟨18, true, (220617/500000)⟩⟩, ⟨.polynomial 39, [16, 46, 36], ⟨78, true, (43969/125000)⟩⟩, ⟨.polynomial 40, [17, 11, 36], ⟨69, true, (15183/31250)⟩⟩, ⟨.polynomial 91, [48, 35, 15], ⟨69, false, (286341/500000)⟩⟩, ⟨.polynomial 41, [13, 36, 11], ⟨78, false, (106113/250000)⟩⟩, ⟨.polynomial 41, [3, 14, 12], ⟨89, true, (160759/200000)⟩⟩]
def state54 : List Endpoint := [⟨89, true, (160759/200000)⟩, ⟨78, false, (106113/250000)⟩, ⟨69, false, (286341/500000)⟩, ⟨69, true, (15183/31250)⟩, ⟨78, true, (43969/125000)⟩, ⟨18, true, (220617/500000)⟩, ⟨58, true, (779411/1000000)⟩, ⟨45, true, (6513/15625)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 44, [11, 49, 33], ⟨245, true, (204303/500000)⟩⟩, ⟨.polynomial 45, [50, 21, 10], ⟨256, true, (12089/31250)⟩⟩, ⟨.polynomial 120, [51, 31, 34], ⟨258, true, (144813/200000)⟩⟩, ⟨.polynomial 47, [23, 25, 44], ⟨278, true, (358327/1000000)⟩⟩, ⟨.polynomial 107, [0, 21, 17], ⟨289, true, (768087/1000000)⟩⟩, ⟨.polynomial 92, [53, 52, 15], ⟨347, true, (303971/1000000)⟩⟩, ⟨.polynomial 56, [18], ⟨134, false, (838981/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 8,9, true⟩, [46, 39, 11, 15, 45, 30], ⟨789, false, (1829/6250)⟩⟩]
def state55 : List Endpoint := [⟨789, false, (1829/6250)⟩, ⟨134, false, (838981/1000000)⟩, ⟨347, true, (303971/1000000)⟩, ⟨289, true, (768087/1000000)⟩, ⟨278, true, (358327/1000000)⟩, ⟨258, true, (144813/200000)⟩, ⟨256, true, (12089/31250)⟩, ⟨245, true, (204303/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [10, 48, 23, 29, 15, 42, 53], ⟨457, true, (178163/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [11, 49, 24, 30, 15, 28, 32], ⟨578, true, (302339/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [11, 51, 61, 31, 17, 1, 56], ⟨456, true, (182613/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, true⟩, [12, 52, 62, 32, 17, 1], ⟨568, true, (237017/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [13, 53, 63, 33, 12, 25], ⟨689, true, (225401/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [51, 0, 16, 64, 52, 38], ⟨56, false, (539489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [52, 1, 17, 65, 42, 9], ⟨268, true, (55287/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [53, 2, 18, 66, 42, 51], ⟨269, false, (264907/500000)⟩⟩]
def state56 : List Endpoint := [⟨269, false, (264907/500000)⟩, ⟨268, true, (55287/500000)⟩, ⟨56, false, (539489/1000000)⟩, ⟨689, true, (225401/1000000)⟩, ⟨568, true, (237017/1000000)⟩, ⟨456, true, (182613/1000000)⟩, ⟨578, true, (302339/1000000)⟩, ⟨457, true, (178163/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [53, 4, 1, 14, 70, 42, 21], ⟨16, true, (132939/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [54, 7, 13, 66, 48, 3, 68], ⟨67, false, (114651/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,9, true⟩, [55, 8, 14, 67, 42, 13], ⟨279, true, (185039/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [3, 59, 0, 39, 18, 8, 64], ⟨457, true, (11231/62500)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 5,8, true⟩, [4, 60, 1, 40, 17, 8, 43], ⟨578, true, (60753/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [14, 65, 35, 15, 78, 77, 75], ⟨27, true, (1143/10000)⟩⟩, ⟨.polynomial 57, [75, 30, 2], ⟨45, true, (42551/100000)⟩⟩, ⟨.polynomial 95, [31, 27, 2], ⟨58, true, (808331/1000000)⟩⟩]
def state57 : List Endpoint := [⟨58, true, (808331/1000000)⟩, ⟨45, true, (42551/100000)⟩, ⟨27, true, (1143/10000)⟩, ⟨578, true, (60753/200000)⟩, ⟨457, true, (11231/62500)⟩, ⟨279, true, (185039/1000000)⟩, ⟨67, false, (114651/500000)⟩, ⟨16, true, (132939/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨58, true, (808331/1000000)⟩, ⟨45, true, (42551/100000)⟩, ⟨27, true, (1143/10000)⟩, ⟨578, true, (60753/200000)⟩, ⟨457, true, (11231/62500)⟩, ⟨67, false, (114651/500000)⟩, ⟨16, true, (132939/500000)⟩, ⟨56, false, (539489/1000000)⟩, ⟨689, true, (225401/1000000)⟩, ⟨789, false, (1829/6250)⟩, ⟨69, true, (15183/31250)⟩, ⟨78, true, (43969/125000)⟩, ⟨247, true, (36147/250000)⟩, ⟨79, true, (7097/31250)⟩, ⟨59, true, (8767/50000)⟩, ⟨145, false, (153/500)⟩, ⟨258, false, (26009136967/31500500000)⟩, ⟨89, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (21563537267299/62750000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨25, true, (5491363033/31500500000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 6, 7, 10, 11, 16, 27, 28, 35, 39, 49, 59, 61, 62, 64, 65, 66, 67, 69, 73, 74, 75, 76, 79] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 58, [6, 25, 20], ⟨18, true, (225939/500000)⟩⟩, ⟨.polynomial 111, [26, 11, 9], ⟨89, true, (804257/1000000)⟩⟩, ⟨.polynomial 64, [14, 25, 6], ⟨245, true, (104321/250000)⟩⟩, ⟨.polynomial 0, [19, 26, 6], ⟨278, false, (428909/1000000)⟩⟩, ⟨.polynomial 76, [4, 30, 18, 3, 21], ⟨15, true, (44041/250000)⟩⟩, ⟨.polynomial 78, [6, 26, 0, 27, 20], ⟨59, true, (182861/1000000)⟩⟩, ⟨.polynomial 8, [3, 27, 30, 28, 21], ⟨259, true, (231261/1000000)⟩⟩, ⟨.polynomial 114, [32, 25, 17, 26, 12], ⟨689, true, (234771/1000000)⟩⟩]
def state58 : List Endpoint := [⟨689, true, (234771/1000000)⟩, ⟨259, true, (231261/1000000)⟩, ⟨59, true, (182861/1000000)⟩, ⟨15, true, (44041/250000)⟩, ⟨278, false, (428909/1000000)⟩, ⟨245, true, (104321/250000)⟩, ⟨89, true, (804257/1000000)⟩, ⟨18, true, (225939/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 125, [10, 11, 19, 31, 4], ⟨57, true, (7861/50000)⟩⟩, ⟨.polynomial 126, [20, 27, 22, 28, 18], ⟨67, true, (91979/500000)⟩⟩, ⟨.polynomial 127, [29, 4, 2, 1, 28, 10, 17], ⟨789, true, (59821/250000)⟩⟩, ⟨.polynomial 20, [22, 4, 0, 38, 9, 34, 27], ⟨79, true, (239629/1000000)⟩⟩, ⟨.polynomial 40, [2, 0, 30], ⟨69, true, (516587/1000000)⟩⟩, ⟨.polynomial 91, [38, 30, 5], ⟨69, false, (137181/250000)⟩⟩, ⟨.polynomial 91, [39, 1, 31], ⟨689, false, (66727/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 6,8, true⟩, [1, 33, 3, 5, 40, 0], ⟨678, false, (1787/20000)⟩⟩]
def state59 : List Endpoint := [⟨678, false, (1787/20000)⟩, ⟨689, false, (66727/250000)⟩, ⟨69, false, (137181/250000)⟩, ⟨69, true, (516587/1000000)⟩, ⟨79, true, (239629/1000000)⟩, ⟨789, true, (59821/250000)⟩, ⟨67, true, (91979/500000)⟩, ⟨57, true, (7861/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ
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
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  exact false_of_endpoints (index := areaIndex (6,7,8))
    (l := 35) (u := 0) (low := (93/1000)) (high := (1787/20000))
    hstate59 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRppmmmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpmmm
