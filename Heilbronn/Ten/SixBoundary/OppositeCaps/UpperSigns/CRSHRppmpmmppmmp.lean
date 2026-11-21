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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmpmmppmm

/-! The scalar contradiction of the CR/SH route Rppmpmmppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppmmp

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

def facts : List SFact := [Bracket.fact (8,1,6) true, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (6,9,2) true, Bracket.fact (7,4,0) false, Bracket.fact (6,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (0,7,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) false, Bracket.fact (3,5,6) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (0,7,9) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) false :: Bracket.fact (3,5,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) false hBQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) true hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1476981353/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-17361023903/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-27235840523/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((8598010249/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-34720259853/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-21986653587/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7566853467/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-41979/500000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-61583983621/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((50079909819/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-3177952141/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (134081357093/200000000000)⟩, ⟨149, false, (459393/1000000)⟩, ⟨148, false, (369111/500000)⟩, ⟨146, false, (645303/1000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨378, false, (53876365549/100000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨348, false, (169567009623/500000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨289, false, (41797549623/50000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨245, false, (621852281127/1000000000000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨18, false, (738217/1000000)⟩, ⟨59, false, (635992920191/1000000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨15, false, (25808804537/40000000000)⟩, ⟨49, false, (20213335143/25000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨45, false, (32278330359/50000000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨28, false, (469928191759/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (159099378659/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨389, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨289, true, (279/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (378147718873/1000000000000)⟩, ⟨249, true, (191008117491/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (199531614627/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmpmmppmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (134081357093/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((134081357093/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (459393/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((459393/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (369111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((369111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (645303/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((645303/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (324730440183/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((324730440183/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (53876365549/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((53876365549/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (5335974689/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((5335974689/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (65682924763/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((65682924763/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (34961/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((34961/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (202669604439/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((202669604439/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (169567009623/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((169567009623/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (218391/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((218391/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (41797549623/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((41797549623/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (272624209427/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((272624209427/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (382584895231/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((382584895231/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (104513892803/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((104513892803/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (21384777959/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((21384777959/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218391/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218391/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (621852281127/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((621852281127/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (172931120681/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((172931120681/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (738217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((738217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (635992920191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((635992920191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (6917258961/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((6917258961/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (25808804537/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((25808804537/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (20213335143/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((20213335143/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (738217/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((738217/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (32278330359/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((32278330359/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (6454694919/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((6454694919/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (34961/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((34961/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (283460456567/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((283460456567/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (469928191759/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((469928191759/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (159099378659/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-159099378659/500000000000))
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
    floor_seed hs (4,5,1) true (31609/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31609/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (5039/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-5039/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (378147718873/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-378147718873/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (191008117491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-191008117491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (199531614627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-199531614627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (7109880129/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-7109880129/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (540607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmpmmppmm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-540607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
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
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,0,2,8,9⟩
def clause : Clause := [[(1,[27, 789]), (-1,[78, 279]), (-1,[79, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(1,[18, 689]), (-1,[68, 189]), (-1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,0,4,5,8⟩
def clause : Clause := [[(1,[49, 589]), (-1,[59, 489]), (-1,[89, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (1,[125, 47]), (-1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 9 2 3 5 1
def clause : Clause := [[(-1,[235, 19]), (-1,[135, 29]), (1,[125, 39]), (-1,[123, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 6 0 5 8 9
def clause : Clause := [[(1,[58, 269]), (-1,[589, 26]), (-1,[89, 256]), (-1,[59, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(-1,[135, 279]), (-1,[159, 237]), (1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 4 1 6 7
def clause : Clause := [[(-1,[146, 279]), (-1,[167, 249]), (1,[467, 129]), (-1,[147, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (-1,[178, 249]), (1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 1 6 8
def clause : Clause := [[(1,[16, 389]), (-1,[168, 39]), (-1,[68, 139]), (-1,[18, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 6 9
def clause : Clause := [[(-1,[236, 149]), (-1,[369, 124]), (1,[269, 134]), (-1,[239, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 7 2 4 5 6
def clause : Clause := [[(-1,[245, 167]), (1,[456, 127]), (-1,[256, 147]), (-1,[246, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 8 0 2 7 9
def clause : Clause := [[(1,[27, 189]), (-1,[279, 18]), (-1,[79, 128]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(-1,[356, 178]), (1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(-1,[356, 189]), (1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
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
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 9 2 3 5 1
def clause : Clause := [[(-1,[235, 169]), (1,[135, 269]), (-1,[125, 369]), (-1,[123, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 2 3 5
def clause : Clause := [[(-1,[23, 579]), (-1,[235, 79]), (-1,[35, 279]), (1,[25, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 9 2 4 5 1
def clause : Clause := [[(-1,[245, 179]), (-1,[145, 279]), (1,[125, 479]), (-1,[124, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,7,9)
def clause : Clause := [[(-1,[27]), (-1,[79]), (1,[29]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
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
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (0,2,3,6,9) true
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
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := earSupportTerms (9,8,3,2,0) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,9) 7
def clause : Clause := [[(1,[29]), (-1,[27]), (-1,[279]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(1,[135, 269]), (-1,[159, 236]), (-1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 4 5 7
def clause : Clause := [[(-1,[45, 137]), (-1,[457, 13]), (-1,[57, 134]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (-1,[135, 279]), (1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.supportPent (8,3,2,0,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C89

namespace C90
def rel : Relation := Relation.supportPent (4,5,9,7,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C90

namespace C91
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(1,[136, 247]), (-1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 2 6 0 4 5 9
def clause : Clause := [[(1,[45, 269]), (-1,[459, 26]), (-1,[59, 246]), (-1,[49, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C99

namespace C100
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(-1,[245, 146]), (1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(-1,[236, 146]), (-1,[246, 136]), (1,[126, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(-1,[145, 279]), (-1,[159, 247]), (1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (3,5,7) 6
def clause : Clause := [[(1,[357]), (-1,[356]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(-1,[237, 167]), (-1,[127, 367]), (1,[267, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(1,[345, 126]), (1,[145, 236]), (-1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨4,2,5,6,7⟩
def clause : Clause := [[(-1,[245, 467]), (-1,[246, 457]), (1,[247, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (-1,[147, 567]), (1,[467, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,6,9) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by simpa [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C60.terms (by simpa [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C61.terms (by
      have h := p.upper_area.1
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.2
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 8 3 2 0 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,8,3) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,8,3) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,3,2,0,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,7,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 75, 47], ⟨126, false, (125391/250000)⟩⟩, ⟨.polynomial 1, [14, 67, 35], ⟨127, false, (359249/1000000)⟩⟩, ⟨.polynomial 2, [2, 37, 36], ⟨789, false, (484407/1000000)⟩⟩, ⟨.polynomial 3, [106, 95, 104, 101, 34], ⟨13, true, (27617/250000)⟩⟩, ⟨.polynomial 4, [107, 86, 103, 101, 31], ⟨28, true, (27381/250000)⟩⟩, ⟨.polynomial 5, [108, 76, 104, 86, 36], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [82, 78, 81, 79, 24], ⟨126, true, (160343/1000000)⟩⟩, ⟨.polynomial 7, [110, 68, 3, 88, 35], ⟨123, true, (109107/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (109107/1000000)⟩, ⟨126, true, (160343/1000000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨28, true, (27381/250000)⟩, ⟨13, true, (27617/250000)⟩, ⟨789, false, (484407/1000000)⟩, ⟨127, false, (359249/1000000)⟩, ⟨126, false, (125391/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 70, 86, 71, 15], ⟨234, true, (113711/1000000)⟩⟩, ⟨.polynomial 9, [0, 56, 84, 72, 26], ⟨346, true, (551/5000)⟩⟩, ⟨.polynomial 10, [100, 58, 99, 59, 36], ⟨589, true, (97681/1000000)⟩⟩, ⟨.polynomial 11, [112, 72, 103, 3, 26], ⟨13, true, (71/625)⟩⟩, ⟨.polynomial 12, [88, 52, 81, 62, 27], ⟨149, true, (119383/1000000)⟩⟩, ⟨.polynomial 13, [89, 51, 6, 59, 16], ⟨127, true, (61563/500000)⟩⟩, ⟨.polynomial 14, [77, 49, 71, 60, 16], ⟨137, true, (7661/62500)⟩⟩, ⟨.polynomial 15, [90, 58, 87, 62, 14], ⟨456, true, (12933/125000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (12933/125000)⟩, ⟨137, true, (7661/62500)⟩, ⟨127, true, (61563/500000)⟩, ⟨149, true, (119383/1000000)⟩, ⟨13, true, (71/625)⟩, ⟨589, true, (97681/1000000)⟩, ⟨346, true, (551/5000)⟩, ⟨234, true, (113711/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [100, 82, 99, 83, 13], ⟨27, true, (13391/125000)⟩⟩, ⟨.polynomial 17, [12, 68, 99, 95, 29], ⟨38, true, (113761/1000000)⟩⟩, ⟨.polynomial 18, [111, 7, 100, 67, 40], ⟨489, true, (106163/1000000)⟩⟩, ⟨.polynomial 19, [104, 52, 101, 56, 39], ⟨689, true, (122577/1000000)⟩⟩, ⟨.polynomial 20, [109, 1, 102, 68, 44], ⟨589, true, (116459/1000000)⟩⟩, ⟨.polynomial 21, [98, 109, 71, 4, 97, 112, 36], ⟨47, true, (4977/40000)⟩⟩, ⟨.polynomial 22, [103, 108, 83, 121, 14, 111, 37], ⟨39, true, (299019/1000000)⟩⟩, ⟨.polynomial 23, [59, 14, 76, 99, 79, 98, 39], ⟨136, true, (1143/8000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (1143/8000)⟩, ⟨39, true, (299019/1000000)⟩, ⟨47, true, (4977/40000)⟩, ⟨589, true, (116459/1000000)⟩, ⟨689, true, (122577/1000000)⟩, ⟨489, true, (106163/1000000)⟩, ⟨38, true, (113761/1000000)⟩, ⟨27, true, (13391/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [3, 124, 106, 96, 113, 92, 46], ⟨269, true, (117179/1000000)⟩⟩, ⟨.polynomial 25, [86, 91, 65, 104, 83, 11, 31], ⟨257, true, (31491/200000)⟩⟩, ⟨.polynomial 26, [73, 92, 64, 100, 72, 1, 39], ⟨467, true, (33183/250000)⟩⟩, ⟨.polynomial 27, [73, 92, 62, 101, 72, 93, 40], ⟨478, true, (160333/1000000)⟩⟩, ⟨.polynomial 28, [65, 5, 113, 84, 115, 81, 32], ⟨16, true, (122721/1000000)⟩⟩, ⟨.polynomial 29, [109, 16, 82, 105, 23, 76, 40], ⟨269, true, (63313/500000)⟩⟩, ⟨.polynomial 30, [132, 73, 125, 102, 131, 14, 47], ⟨56, true, (4057/31250)⟩⟩, ⟨.polynomial 31, [108, 69, 103, 77, 106, 73, 29], ⟨456, true, (15047/125000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (15047/125000)⟩, ⟨56, true, (4057/31250)⟩, ⟨269, true, (63313/500000)⟩, ⟨16, true, (122721/1000000)⟩, ⟨478, true, (160333/1000000)⟩, ⟨467, true, (33183/250000)⟩, ⟨257, true, (31491/200000)⟩, ⟨269, true, (117179/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨456, true, (15047/125000)⟩, ⟨56, true, (4057/31250)⟩, ⟨269, true, (63313/500000)⟩, ⟨16, true, (122721/1000000)⟩, ⟨478, true, (160333/1000000)⟩, ⟨467, true, (33183/250000)⟩, ⟨257, true, (31491/200000)⟩, ⟨136, true, (1143/8000)⟩, ⟨47, true, (4977/40000)⟩, ⟨589, true, (116459/1000000)⟩, ⟨689, true, (122577/1000000)⟩, ⟨38, true, (113761/1000000)⟩, ⟨137, true, (7661/62500)⟩, ⟨127, true, (61563/500000)⟩, ⟨149, true, (119383/1000000)⟩, ⟨13, true, (71/625)⟩, ⟨346, true, (551/5000)⟩, ⟨234, true, (113711/1000000)⟩, ⟨123, true, (109107/1000000)⟩, ⟨126, true, (160343/1000000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨28, true, (27381/250000)⟩, ⟨127, false, (359249/1000000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨149, false, (459393/1000000)⟩, ⟨148, false, (369111/500000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨378, false, (53876365549/100000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨348, false, (169567009623/500000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨289, false, (41797549623/50000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨245, false, (621852281127/1000000000000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨59, false, (635992920191/1000000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨15, false, (25808804537/40000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨28, false, (469928191759/1000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (159099378659/500000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (378147718873/1000000000000)⟩, ⟨249, true, (191008117491/500000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨29, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 30, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 80, 81, 82, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 98, 100, 102, 104, 105, 106, 107, 108, 109, 110, 113, 114, 115, 117, 119, 120, 121, 123, 124, 126, 128, 130, 131, 133, 134, 135] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [84, 53, 2, 63, 83, 57, 22], ⟨469, true, (155749/1000000)⟩⟩, ⟨.polynomial 33, [79, 93, 91, 81, 101, 55, 24], ⟨27, true, (11611/100000)⟩⟩, ⟨.polynomial 34, [75, 56, 72, 62, 74, 58, 31], ⟨567, true, (24431/250000)⟩⟩, ⟨.polynomial 35, [76, 55, 71, 63, 74, 59, 32], ⟨569, true, (6203/50000)⟩⟩, ⟨.polynomial 36, [103, 61, 100, 74, 19, 1, 34], ⟨67, true, (99911/1000000)⟩⟩, ⟨.polynomial 37, [22, 62, 90, 75, 23, 10, 38], ⟨267, true, (102567/1000000)⟩⟩, ⟨.polynomial 38, [83, 62, 72, 75, 80, 68, 39], ⟨568, true, (20151/200000)⟩⟩, ⟨.polynomial 39, [95, 62, 89, 75, 25, 3, 37], ⟨269, true, (144783/1000000)⟩⟩]
def state4 : List Endpoint := [⟨269, true, (144783/1000000)⟩, ⟨568, true, (20151/200000)⟩, ⟨267, true, (102567/1000000)⟩, ⟨67, true, (99911/1000000)⟩, ⟨569, true, (6203/50000)⟩, ⟨567, true, (24431/250000)⟩, ⟨27, true, (11611/100000)⟩, ⟨469, true, (155749/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [111, 66, 96, 98, 107, 86, 58], ⟨379, true, (123003/1000000)⟩⟩, ⟨.polynomial 41, [95, 62, 75, 87, 94, 67, 46], ⟨479, true, (122289/1000000)⟩⟩, ⟨.polynomial 42, [8, 100, 88], ⟨29, true, (30211/100000)⟩⟩, ⟨.polynomial 43, [19, 104, 74], ⟨14, true, (12417/40000)⟩⟩, ⟨.polynomial 44, [15, 103, 68], ⟨18, true, (308721/1000000)⟩⟩, ⟨.polynomial 45, [104, 54, 23], ⟨69, false, (649079/1000000)⟩⟩, ⟨.polynomial 46, [98, 95, 14], ⟨245, true, (38297/125000)⟩⟩, ⟨.polynomial 47, [54, 28, 78], ⟨247, false, (328719/500000)⟩⟩]
def state5 : List Endpoint := [⟨247, false, (328719/500000)⟩, ⟨245, true, (38297/125000)⟩, ⟨69, false, (649079/1000000)⟩, ⟨18, true, (308721/1000000)⟩, ⟨14, true, (12417/40000)⟩, ⟨29, true, (30211/100000)⟩, ⟨479, true, (122289/1000000)⟩, ⟨379, true, (123003/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [100, 8, 15], ⟨249, true, (98383/250000)⟩⟩, ⟨.polynomial 49, [30, 95, 70], ⟨129, true, (154563/500000)⟩⟩, ⟨.polynomial 50, [12, 97, 69], ⟨278, true, (288567/1000000)⟩⟩, ⟨.polynomial 51, [98, 11, 29], ⟨289, true, (9009/25000)⟩⟩, ⟨.polynomial 52, [36, 90, 25], ⟨347, true, (83983/250000)⟩⟩, ⟨.polynomial 53, [94, 89, 17], ⟨359, true, (15503/50000)⟩⟩, ⟨.polynomial 54, [85, 27, 79], ⟨146, true, (79683/250000)⟩⟩, ⟨.polynomial 55, [86, 27, 77], ⟨148, true, (346333/1000000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (346333/1000000)⟩, ⟨146, true, (79683/250000)⟩, ⟨359, true, (15503/50000)⟩, ⟨347, true, (83983/250000)⟩, ⟨289, true, (9009/25000)⟩, ⟨278, true, (288567/1000000)⟩, ⟨129, true, (154563/500000)⟩, ⟨249, true, (98383/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [85, 21, 81], ⟨156, true, (70931/250000)⟩⟩, ⟨.polynomial 57, [14, 11], ⟨26, true, (4417/40000)⟩⟩, ⟨.polynomial 58, [2, 49], ⟨489, true, (119369/1000000)⟩⟩, ⟨.polynomial 59, [44], ⟨123, true, (113711/1000000)⟩⟩, ⟨.polynomial 60, [124], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 61, [105], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 62, [104], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [79, 109, 121, 29, 52, 72], ⟨78, false, (281503/500000)⟩⟩]
def state7 : List Endpoint := [⟨78, false, (281503/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (113711/1000000)⟩, ⟨489, true, (119369/1000000)⟩, ⟨26, true, (4417/40000)⟩, ⟨156, true, (70931/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 2,1, false⟩, [80, 110, 122, 30, 133, 67], ⟨127, false, (351103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 2,8, true⟩, [81, 111, 123, 31, 82, 67], ⟨278, false, (25551/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [82, 112, 124, 32, 132, 19, 98], ⟨457, true, (28381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [83, 113, 125, 33, 124, 15], ⟨789, true, (172961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [81, 99, 129, 44, 130, 100, 95], ⟨579, true, (7277/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [81, 98, 130, 132, 11, 118, 56], ⟨267, true, (52609/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 31, 129, 39, 141, 126, 125], ⟨236, true, (22601/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,3, false⟩, [81, 2, 129, 134, 142, 127, 59], ⟨237, true, (1952/15625)⟩⟩]
def state8 : List Endpoint := [⟨237, true, (1952/15625)⟩, ⟨236, true, (22601/200000)⟩, ⟨267, true, (52609/500000)⟩, ⟨579, true, (7277/62500)⟩, ⟨789, true, (172961/1000000)⟩, ⟨457, true, (28381/200000)⟩, ⟨278, false, (25551/40000)⟩, ⟨127, false, (351103/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨237, true, (1952/15625)⟩, ⟨236, true, (22601/200000)⟩, ⟨267, true, (52609/500000)⟩, ⟨579, true, (7277/62500)⟩, ⟨789, true, (172961/1000000)⟩, ⟨457, true, (28381/200000)⟩, ⟨278, false, (25551/40000)⟩, ⟨127, false, (351103/1000000)⟩, ⟨78, false, (281503/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (113711/1000000)⟩, ⟨489, true, (119369/1000000)⟩, ⟨156, true, (70931/250000)⟩, ⟨148, true, (346333/1000000)⟩, ⟨146, true, (79683/250000)⟩, ⟨359, true, (15503/50000)⟩, ⟨347, true, (83983/250000)⟩, ⟨278, true, (288567/1000000)⟩, ⟨129, true, (154563/500000)⟩, ⟨249, true, (98383/250000)⟩, ⟨247, false, (328719/500000)⟩, ⟨245, true, (38297/125000)⟩, ⟨18, true, (308721/1000000)⟩, ⟨14, true, (12417/40000)⟩, ⟨29, true, (30211/100000)⟩, ⟨479, true, (122289/1000000)⟩, ⟨379, true, (123003/1000000)⟩, ⟨269, true, (144783/1000000)⟩, ⟨568, true, (20151/200000)⟩, ⟨67, true, (99911/1000000)⟩, ⟨456, true, (15047/125000)⟩, ⟨467, true, (33183/250000)⟩, ⟨257, true, (31491/200000)⟩, ⟨136, true, (1143/8000)⟩, ⟨589, true, (116459/1000000)⟩, ⟨38, true, (113761/1000000)⟩, ⟨137, true, (7661/62500)⟩, ⟨127, true, (61563/500000)⟩, ⟨149, true, (119383/1000000)⟩, ⟨234, true, (113711/1000000)⟩, ⟨126, true, (160343/1000000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨149, false, (459393/1000000)⟩, ⟨148, false, (369111/500000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨378, false, (53876365549/100000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨348, false, (169567009623/500000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨245, false, (621852281127/1000000000000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 40, 45, 46, 47, 49, 51, 52, 53, 54, 57, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 85, 86, 87, 88, 91, 93, 94, 96, 97, 99, 101, 103, 104, 105, 106, 107, 108, 113, 114, 115, 116, 117, 118, 119, 121, 124, 125, 127, 128, 129, 130, 131, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 5,9, false⟩, [8, 66, 93, 31, 95, 3, 36], ⟨569, true, (14329/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [9, 67, 94, 32, 92, 5], ⟨689, true, (17901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [61, 34, 88, 89, 60, 78], ⟨146, false, (593367/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [62, 35, 89, 90, 59, 13], ⟨156, false, (631789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [62, 20, 46, 91, 45, 86], ⟨346, true, (28843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [63, 21, 47, 92, 26, 45], ⟨469, true, (31259/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [28, 39, 8, 93, 95, 87, 83], ⟨368, true, (119311/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [64, 1, 36, 94, 61, 51], ⟨169, false, (117859/250000)⟩⟩]
def state9 : List Endpoint := [⟨169, false, (117859/250000)⟩, ⟨368, true, (119311/1000000)⟩, ⟨469, true, (31259/200000)⟩, ⟨346, true, (28843/250000)⟩, ⟨156, false, (631789/1000000)⟩, ⟨146, false, (593367/1000000)⟩, ⟨689, true, (17901/125000)⟩, ⟨569, true, (14329/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [63, 38, 93, 94, 92, 11, 12], ⟨679, true, (52783/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [63, 76, 93, 48, 99, 89, 26], ⟨357, true, (178399/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [64, 77, 94, 49, 11, 45, 88], ⟨367, true, (104919/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [65, 78, 95, 50, 97, 25, 10], ⟨567, true, (136887/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [18, 78, 97, 14, 35, 17, 87], ⟨456, true, (26237/200000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,9, false⟩, [19, 79, 98, 15, 34, 40, 26], ⟨469, true, (159709/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [67, 30, 49, 9, 31, 88, 85], ⟨569, true, (172197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [68, 88, 53, 33, 98, 65], ⟨357, false, (640659/1000000)⟩⟩]
def state10 : List Endpoint := [⟨357, false, (640659/1000000)⟩, ⟨569, true, (172197/1000000)⟩, ⟨469, true, (159709/1000000)⟩, ⟨456, true, (26237/200000)⟩, ⟨567, true, (136887/1000000)⟩, ⟨367, true, (104919/1000000)⟩, ⟨357, true, (178399/500000)⟩, ⟨679, true, (52783/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [69, 89, 54, 34, 25, 26], ⟨457, false, (263063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [68, 3, 95, 12, 120, 119, 43], ⟨26, true, (144097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [69, 4, 96, 13, 30, 106, 38], ⟨126, true, (208091/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 91, 57, 9, 100, 94, 34], ⟨478, true, (3069/15625)⟩⟩, ⟨.barycentric ⟨(3,5,7), 6, 4,5, true⟩, [4, 8, 9, 99, 29, 3], ⟨456, false, (49931/200000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [68, 87, 14, 10, 32, 115, 45], ⟨16, true, (41779/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [68, 20, 100, 15, 22, 41, 106], ⟨267, true, (32011/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [20, 93, 56, 96, 111, 4], ⟨127, true, (141387/1000000)⟩⟩]
def state11 : List Endpoint := [⟨127, true, (141387/1000000)⟩, ⟨267, true, (32011/250000)⟩, ⟨16, true, (41779/250000)⟩, ⟨456, false, (49931/200000)⟩, ⟨478, true, (3069/15625)⟩, ⟨126, true, (208091/1000000)⟩, ⟨26, true, (144097/1000000)⟩, ⟨457, false, (263063/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨127, true, (141387/1000000)⟩, ⟨267, true, (32011/250000)⟩, ⟨16, true, (41779/250000)⟩, ⟨456, false, (49931/200000)⟩, ⟨478, true, (3069/15625)⟩, ⟨126, true, (208091/1000000)⟩, ⟨26, true, (144097/1000000)⟩, ⟨569, true, (172197/1000000)⟩, ⟨456, true, (26237/200000)⟩, ⟨567, true, (136887/1000000)⟩, ⟨367, true, (104919/1000000)⟩, ⟨679, true, (52783/500000)⟩, ⟨169, false, (117859/250000)⟩, ⟨368, true, (119311/1000000)⟩, ⟨156, false, (631789/1000000)⟩, ⟨146, false, (593367/1000000)⟩, ⟨689, true, (17901/125000)⟩, ⟨236, true, (22601/200000)⟩, ⟨579, true, (7277/62500)⟩, ⟨457, true, (28381/200000)⟩, ⟨127, false, (351103/1000000)⟩, ⟨78, false, (281503/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (113711/1000000)⟩, ⟨146, true, (79683/250000)⟩, ⟨14, true, (12417/40000)⟩, ⟨29, true, (30211/100000)⟩, ⟨379, true, (123003/1000000)⟩, ⟨467, true, (33183/250000)⟩, ⟨257, true, (31491/200000)⟩, ⟨136, true, (1143/8000)⟩, ⟨38, true, (113761/1000000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨149, false, (459393/1000000)⟩, ⟨148, false, (369111/500000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨348, false, (169567009623/500000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 16, 17, 20, 21, 22, 25, 27, 29, 31, 32, 33, 34, 35, 36, 40, 49, 50, 52, 57, 58, 59, 61, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [15, 59, 30, 62, 70, 32], ⟨137, true, (26233/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [16, 60, 31, 63, 24, 4], ⟨457, false, (249209/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [38, 59, 6, 64, 45, 71], ⟨347, false, (160437/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,8, true⟩, [39, 60, 7, 65, 45, 42], ⟨378, false, (534061/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [18, 63, 13, 65, 82, 29, 21], ⟨237, true, (17199/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [17, 16, 61, 64, 93, 11, 33], ⟨27, true, (14433/100000)⟩⟩, ⟨.polynomial 63, [85, 60], ⟨289, true, (194561/500000)⟩⟩, ⟨.polynomial 64, [13, 92, 82], ⟨24, true, (330097/1000000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (330097/1000000)⟩, ⟨289, true, (194561/500000)⟩, ⟨27, true, (14433/100000)⟩, ⟨237, true, (17199/125000)⟩, ⟨378, false, (534061/1000000)⟩, ⟨347, false, (160437/250000)⟩, ⟨457, false, (249209/1000000)⟩, ⟨137, true, (26233/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [2, 88, 80], ⟨29, true, (33033/100000)⟩⟩, ⟨.polynomial 66, [92, 89, 27], ⟨59, true, (9451/31250)⟩⟩, ⟨.polynomial 67, [12, 91, 68], ⟨18, true, (88279/250000)⟩⟩, ⟨.polynomial 68, [28, 85, 78], ⟨235, true, (59801/200000)⟩⟩, ⟨.polynomial 69, [87, 86, 20], ⟨245, true, (63437/200000)⟩⟩, ⟨.polynomial 0, [61, 88, 18], ⟨146, false, (572473/1000000)⟩⟩, ⟨.polynomial 70, [45, 14, 75], ⟨125, true, (195921/500000)⟩⟩, ⟨.polynomial 71, [20, 88, 73], ⟨128, true, (394091/1000000)⟩⟩]
def state13 : List Endpoint := [⟨128, true, (394091/1000000)⟩, ⟨125, true, (195921/500000)⟩, ⟨146, false, (572473/1000000)⟩, ⟨245, true, (63437/200000)⟩, ⟨235, true, (59801/200000)⟩, ⟨18, true, (88279/250000)⟩, ⟨59, true, (9451/31250)⟩, ⟨29, true, (33033/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [83, 82, 23], ⟨359, true, (358197/1000000)⟩⟩, ⟨.polynomial 73, [49, 30, 75], ⟨138, true, (177593/500000)⟩⟩, ⟨.polynomial 74, [17, 47, 74], ⟨139, true, (10849/31250)⟩⟩, ⟨.polynomial 75, [29, 32, 74], ⟨378, true, (31723/100000)⟩⟩, ⟨.polynomial 76, [82, 24, 77], ⟨148, true, (23901/62500)⟩⟩, ⟨.polynomial 77, [82, 30, 80], ⟨156, true, (322887/1000000)⟩⟩, ⟨.polynomial 78, [81, 78, 33], ⟨169, true, (145783/500000)⟩⟩, ⟨.polynomial 4, [112, 102, 14, 56, 75], ⟨28, true, (61801/500000)⟩⟩]
def state14 : List Endpoint := [⟨28, true, (61801/500000)⟩, ⟨169, true, (145783/500000)⟩, ⟨156, true, (322887/1000000)⟩, ⟨148, true, (23901/62500)⟩, ⟨378, true, (31723/100000)⟩, ⟨139, true, (10849/31250)⟩, ⟨138, true, (177593/500000)⟩, ⟨359, true, (358197/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 7, [113, 92, 48, 12, 77], ⟨123, true, (16929/100000)⟩⟩, ⟨.polynomial 8, [0, 94, 102, 95, 64], ⟨234, true, (15279/125000)⟩⟩, ⟨.polynomial 9, [0, 52, 101, 96, 74], ⟨346, true, (118481/1000000)⟩⟩, ⟨.polynomial 13, [103, 86, 32, 89, 13], ⟨127, true, (146547/1000000)⟩⟩, ⟨.polynomial 79, [98, 87, 60, 90, 14], ⟨137, true, (8497/62500)⟩⟩, ⟨.polynomial 15, [104, 7, 103, 55, 32], ⟨126, true, (59753/250000)⟩⟩, ⟨.polynomial 80, [90, 4, 11, 17, 13, 106, 70], ⟨249, true, (105853/250000)⟩⟩, ⟨.polynomial 23, [8, 5, 97, 107, 12, 106, 78], ⟨136, true, (154861/1000000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (154861/1000000)⟩, ⟨249, true, (105853/250000)⟩, ⟨126, true, (59753/250000)⟩, ⟨137, true, (8497/62500)⟩, ⟨127, true, (146547/1000000)⟩, ⟨346, true, (118481/1000000)⟩, ⟨234, true, (15279/125000)⟩, ⟨123, true, (16929/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 81, [11, 49, 14, 107, 101, 2, 75], ⟨268, true, (14091/125000)⟩⟩, ⟨.polynomial 82, [93, 50, 14, 107, 16, 3, 73], ⟨269, true, (146917/1000000)⟩⟩, ⟨.polynomial 25, [102, 106, 94, 29, 17, 6, 72], ⟨257, true, (190087/1000000)⟩⟩, ⟨.polynomial 26, [61, 107, 94, 4, 97, 1, 79], ⟨467, true, (75821/500000)⟩⟩, ⟨.polynomial 27, [98, 29, 93, 5, 15, 108, 80], ⟨478, true, (40763/200000)⟩⟩, ⟨.polynomial 83, [123, 8, 56, 61, 120, 107, 77], ⟨47, true, (14679/100000)⟩⟩, ⟨.polynomial 84, [98, 11, 19, 46, 21, 64, 78], ⟨469, true, (97669/500000)⟩⟩, ⟨.polynomial 30, [31, 17, 66, 113, 127, 47, 87], ⟨56, true, (2641/15625)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (2641/15625)⟩, ⟨469, true, (97669/500000)⟩, ⟨47, true, (14679/100000)⟩, ⟨478, true, (40763/200000)⟩, ⟨467, true, (75821/500000)⟩, ⟨257, true, (190087/1000000)⟩, ⟨269, true, (146917/1000000)⟩, ⟨268, true, (14091/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨56, true, (2641/15625)⟩, ⟨469, true, (97669/500000)⟩, ⟨47, true, (14679/100000)⟩, ⟨478, true, (40763/200000)⟩, ⟨467, true, (75821/500000)⟩, ⟨257, true, (190087/1000000)⟩, ⟨268, true, (14091/125000)⟩, ⟨136, true, (154861/1000000)⟩, ⟨126, true, (59753/250000)⟩, ⟨137, true, (8497/62500)⟩, ⟨346, true, (118481/1000000)⟩, ⟨234, true, (15279/125000)⟩, ⟨123, true, (16929/100000)⟩, ⟨28, true, (61801/500000)⟩, ⟨169, true, (145783/500000)⟩, ⟨156, true, (322887/1000000)⟩, ⟨148, true, (23901/62500)⟩, ⟨378, true, (31723/100000)⟩, ⟨138, true, (177593/500000)⟩, ⟨359, true, (358197/1000000)⟩, ⟨128, true, (394091/1000000)⟩, ⟨125, true, (195921/500000)⟩, ⟨245, true, (63437/200000)⟩, ⟨235, true, (59801/200000)⟩, ⟨18, true, (88279/250000)⟩, ⟨59, true, (9451/31250)⟩, ⟨29, true, (33033/100000)⟩, ⟨24, true, (330097/1000000)⟩, ⟨237, true, (17199/125000)⟩, ⟨378, false, (534061/1000000)⟩, ⟨347, false, (160437/250000)⟩, ⟨457, false, (249209/1000000)⟩, ⟨267, true, (32011/250000)⟩, ⟨456, false, (49931/200000)⟩, ⟨569, true, (172197/1000000)⟩, ⟨456, true, (26237/200000)⟩, ⟨567, true, (136887/1000000)⟩, ⟨367, true, (104919/1000000)⟩, ⟨689, true, (17901/125000)⟩, ⟨579, true, (7277/62500)⟩, ⟨127, false, (351103/1000000)⟩, ⟨78, false, (281503/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨149, false, (459393/1000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨14, false, (738217/1000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (7109880129/40000000000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 41, 43, 47, 48, 49, 50, 56, 58, 60, 61, 62, 63, 64, 74, 75, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [16, 76, 18, 35, 78, 15, 52], ⟨568, true, (5137/40000)⟩⟩, ⟨.polynomial 31, [23, 69, 83, 72, 84, 71, 41], ⟨456, true, (133283/1000000)⟩⟩, ⟨.polynomial 31, [24, 70, 84, 73, 85, 72, 35], ⟨127, true, (187443/1000000)⟩⟩, ⟨.polynomial 33, [84, 27, 90, 23, 29, 69, 48], ⟨27, true, (149477/1000000)⟩⟩, ⟨.polynomial 36, [98, 72, 95, 41, 48, 40, 54], ⟨67, true, (13471/100000)⟩⟩, ⟨.polynomial 39, [28, 19, 26, 80, 17, 39, 55], ⟨269, true, (174791/1000000)⟩⟩, ⟨.polynomial 86, [29, 71, 83, 87, 18, 45, 61], ⟨379, true, (5361/40000)⟩⟩, ⟨.polynomial 41, [29, 72, 81, 88, 91, 46, 62], ⟨479, true, (72993/500000)⟩⟩]
def state17 : List Endpoint := [⟨479, true, (72993/500000)⟩, ⟨379, true, (5361/40000)⟩, ⟨269, true, (174791/1000000)⟩, ⟨67, true, (13471/100000)⟩, ⟨27, true, (149477/1000000)⟩, ⟨127, true, (187443/1000000)⟩, ⟨456, true, (133283/1000000)⟩, ⟨568, true, (5137/40000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 42, [4, 95, 89], ⟨29, true, (335477/1000000)⟩⟩, ⟨.polynomial 43, [11, 98, 80], ⟨14, true, (33279/100000)⟩⟩, ⟨.polynomial 87, [12, 97, 2], ⟨49, true, (24111/62500)⟩⟩, ⟨.polynomial 46, [94, 93, 9], ⟨245, true, (319283/1000000)⟩⟩, ⟨.polynomial 88, [69, 95, 20], ⟨146, false, (33847/62500)⟩⟩, ⟨.polynomial 47, [70, 10, 84], ⟨247, false, (593121/1000000)⟩⟩, ⟨.polynomial 48, [97, 8, 15], ⟨249, true, (463129/1000000)⟩⟩, ⟨.polynomial 49, [12, 96, 80], ⟨129, true, (373443/1000000)⟩⟩]
def state18 : List Endpoint := [⟨129, true, (373443/1000000)⟩, ⟨249, true, (463129/1000000)⟩, ⟨247, false, (593121/1000000)⟩, ⟨146, false, (33847/62500)⟩, ⟨245, true, (319283/1000000)⟩, ⟨49, true, (24111/62500)⟩, ⟨14, true, (33279/100000)⟩, ⟨29, true, (335477/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [48, 22, 80], ⟨278, true, (83443/250000)⟩⟩, ⟨.polynomial 51, [23, 11, 55], ⟨289, true, (430727/1000000)⟩⟩, ⟨.polynomial 52, [28, 55, 22], ⟨347, true, (187521/500000)⟩⟩, ⟨.polynomial 54, [90, 23, 87], ⟨146, true, (168821/500000)⟩⟩, ⟨.polynomial 55, [91, 23, 86], ⟨148, true, (77963/200000)⟩⟩, ⟨.polynomial 89, [38, 62], ⟨38, true, (142643/1000000)⟩⟩, ⟨.polynomial 90, [53, 8], ⟨245, false, (593053/1000000)⟩⟩, ⟨.polynomial 91, [37, 10], ⟨149, true, (137217/1000000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (137217/1000000)⟩, ⟨245, false, (593053/1000000)⟩, ⟨38, true, (142643/1000000)⟩, ⟨148, true, (77963/200000)⟩, ⟨146, true, (168821/500000)⟩, ⟨347, true, (187521/500000)⟩, ⟨289, true, (430727/1000000)⟩, ⟨278, true, (83443/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [87, 105, 111, 20, 37, 82], ⟨78, false, (560697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [88, 106, 112, 21, 118, 13, 97], ⟨457, true, (72011/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [89, 107, 113, 22, 112, 8], ⟨789, true, (23063/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [87, 98, 116, 29, 52, 99, 96], ⟨579, true, (14923/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [87, 27, 116, 28, 124, 51, 113], ⟨236, true, (115157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [4, 93, 117, 24, 115, 2], ⟨689, true, (145713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [87, 10, 38, 113, 87], ⟨126, false, (221461/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [88, 11, 39, 114, 87, 15], ⟨269, false, (393951/1000000)⟩⟩]
def state20 : List Endpoint := [⟨269, false, (393951/1000000)⟩, ⟨126, false, (221461/500000)⟩, ⟨689, true, (145713/1000000)⟩, ⟨236, true, (115157/1000000)⟩, ⟨579, true, (14923/125000)⟩, ⟨789, true, (23063/125000)⟩, ⟨457, true, (72011/500000)⟩, ⟨78, false, (560697/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨269, false, (393951/1000000)⟩, ⟨126, false, (221461/500000)⟩, ⟨689, true, (145713/1000000)⟩, ⟨236, true, (115157/1000000)⟩, ⟨579, true, (14923/125000)⟩, ⟨789, true, (23063/125000)⟩, ⟨457, true, (72011/500000)⟩, ⟨149, true, (137217/1000000)⟩, ⟨245, false, (593053/1000000)⟩, ⟨38, true, (142643/1000000)⟩, ⟨148, true, (77963/200000)⟩, ⟨146, true, (168821/500000)⟩, ⟨347, true, (187521/500000)⟩, ⟨278, true, (83443/250000)⟩, ⟨249, true, (463129/1000000)⟩, ⟨247, false, (593121/1000000)⟩, ⟨146, false, (33847/62500)⟩, ⟨245, true, (319283/1000000)⟩, ⟨49, true, (24111/62500)⟩, ⟨14, true, (33279/100000)⟩, ⟨29, true, (335477/1000000)⟩, ⟨379, true, (5361/40000)⟩, ⟨269, true, (174791/1000000)⟩, ⟨127, true, (187443/1000000)⟩, ⟨568, true, (5137/40000)⟩, ⟨469, true, (97669/500000)⟩, ⟨467, true, (75821/500000)⟩, ⟨257, true, (190087/1000000)⟩, ⟨268, true, (14091/125000)⟩, ⟨136, true, (154861/1000000)⟩, ⟨126, true, (59753/250000)⟩, ⟨137, true, (8497/62500)⟩, ⟨234, true, (15279/125000)⟩, ⟨123, true, (16929/100000)⟩, ⟨156, true, (322887/1000000)⟩, ⟨378, true, (31723/100000)⟩, ⟨359, true, (358197/1000000)⟩, ⟨235, true, (59801/200000)⟩, ⟨18, true, (88279/250000)⟩, ⟨24, true, (330097/1000000)⟩, ⟨237, true, (17199/125000)⟩, ⟨378, false, (534061/1000000)⟩, ⟨347, false, (160437/250000)⟩, ⟨457, false, (249209/1000000)⟩, ⟨267, true, (32011/250000)⟩, ⟨569, true, (172197/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨149, false, (459393/1000000)⟩, ⟨389, false, (324730440183/500000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31609/250000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 33, 36, 37, 38, 39, 40, 41, 43, 44, 47, 49, 51, 55, 56, 59, 60, 61, 62, 63, 64, 66, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 126, 127, 128] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [61, 11, 30, 85, 32, 81], ⟨346, true, (121127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [62, 12, 31, 86, 18, 77], ⟨456, true, (68433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [63, 13, 32, 87, 61, 49], ⟨156, false, (301029/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [64, 14, 33, 88, 60, 53], ⟨169, false, (463711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [19, 30, 48, 89, 91, 84, 39], ⟨368, true, (64079/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [63, 29, 33, 89, 88, 9, 10], ⟨679, true, (13501/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [63, 74, 89, 29, 43, 85, 42], ⟨357, true, (15469/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [64, 75, 90, 30, 10, 36, 84], ⟨367, true, (10733/100000)⟩⟩]
def state21 : List Endpoint := [⟨367, true, (10733/100000)⟩, ⟨357, true, (15469/40000)⟩, ⟨679, true, (13501/125000)⟩, ⟨368, true, (64079/500000)⟩, ⟨169, false, (463711/1000000)⟩, ⟨156, false, (301029/500000)⟩, ⟨456, true, (68433/500000)⟩, ⟨346, true, (121127/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [65, 76, 91, 31, 92, 42, 53], ⟨567, true, (39859/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [65, 20, 38, 8, 45, 83, 81], ⟨569, true, (195501/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [66, 83, 41, 22, 89, 86], ⟨157, true, (2339/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 84, 42, 23, 47, 85, 83], ⟨579, true, (7577/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [54, 38, 4, 11, 45, 98, 35], ⟨126, true, (32559/125000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [55, 39, 5, 12, 59, 56], ⟨456, false, (30513/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [69, 39, 91, 13, 110, 53, 34], ⟨26, true, (156429/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [69, 4, 46, 8, 95, 90, 25], ⟨478, true, (22433/100000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (22433/100000)⟩, ⟨26, true, (156429/1000000)⟩, ⟨456, false, (30513/125000)⟩, ⟨126, true, (32559/125000)⟩, ⟨579, true, (7577/62500)⟩, ⟨157, true, (2339/25000)⟩, ⟨569, true, (195501/1000000)⟩, ⟨567, true, (39859/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,1, true⟩, [57, 83, 11, 8, 64, 107, 54], ⟨16, true, (2776/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 6, 2,7, true⟩, [68, 19, 94, 12, 57, 30, 100], ⟨267, true, (68741/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [34, 89, 44, 91, 99, 47], ⟨137, true, (145773/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [35, 90, 45, 92, 66, 5], ⟨457, false, (121411/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [17, 91, 11, 9, 57, 53, 23], ⟨237, true, (157891/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,2, false⟩, [17, 15, 89, 92, 116, 6, 41], ⟨27, true, (154351/1000000)⟩⟩, ⟨.polynomial 64, [7, 115, 107], ⟨24, true, (342429/1000000)⟩⟩, ⟨.polynomial 65, [1, 112, 106], ⟨29, true, (340351/1000000)⟩⟩]
def state23 : List Endpoint := [⟨29, true, (340351/1000000)⟩, ⟨24, true, (342429/1000000)⟩, ⟨27, true, (154351/1000000)⟩, ⟨237, true, (157891/1000000)⟩, ⟨457, false, (121411/500000)⟩, ⟨137, true, (145773/1000000)⟩, ⟨267, true, (68741/500000)⟩, ⟨16, true, (2776/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨29, true, (340351/1000000)⟩, ⟨24, true, (342429/1000000)⟩, ⟨237, true, (157891/1000000)⟩, ⟨457, false, (121411/500000)⟩, ⟨137, true, (145773/1000000)⟩, ⟨267, true, (68741/500000)⟩, ⟨16, true, (2776/15625)⟩, ⟨478, true, (22433/100000)⟩, ⟨26, true, (156429/1000000)⟩, ⟨456, false, (30513/125000)⟩, ⟨126, true, (32559/125000)⟩, ⟨579, true, (7577/62500)⟩, ⟨157, true, (2339/25000)⟩, ⟨569, true, (195501/1000000)⟩, ⟨567, true, (39859/250000)⟩, ⟨367, true, (10733/100000)⟩, ⟨679, true, (13501/125000)⟩, ⟨368, true, (64079/500000)⟩, ⟨456, true, (68433/500000)⟩, ⟨269, false, (393951/1000000)⟩, ⟨126, false, (221461/500000)⟩, ⟨689, true, (145713/1000000)⟩, ⟨236, true, (115157/1000000)⟩, ⟨457, true, (72011/500000)⟩, ⟨149, true, (137217/1000000)⟩, ⟨245, false, (593053/1000000)⟩, ⟨38, true, (142643/1000000)⟩, ⟨146, true, (168821/500000)⟩, ⟨249, true, (463129/1000000)⟩, ⟨247, false, (593121/1000000)⟩, ⟨49, true, (24111/62500)⟩, ⟨14, true, (33279/100000)⟩, ⟨379, true, (5361/40000)⟩, ⟨269, true, (174791/1000000)⟩, ⟨127, true, (187443/1000000)⟩, ⟨257, true, (190087/1000000)⟩, ⟨268, true, (14091/125000)⟩, ⟨136, true, (154861/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨138, false, (65682924763/100000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨134, false, (218391/250000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨39, false, (6454694919/7812500000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 25, 26, 27, 30, 31, 32, 33, 35, 38, 39, 42, 43, 45, 46, 47, 51, 52, 53, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 92, [81, 80, 12], ⟨15, true, (6989/25000)⟩⟩, ⟨.polynomial 66, [82, 79, 12], ⟨59, true, (9601/31250)⟩⟩, ⟨.polynomial 67, [8, 81, 62], ⟨18, true, (22729/62500)⟩⟩, ⟨.polynomial 68, [25, 76, 70], ⟨235, true, (301157/1000000)⟩⟩, ⟨.polynomial 69, [78, 77, 22], ⟨245, true, (161433/500000)⟩⟩, ⟨.polynomial 0, [56, 79, 15], ⟨146, false, (130023/250000)⟩⟩, ⟨.polynomial 70, [41, 40, 18], ⟨125, true, (47109/100000)⟩⟩, ⟨.polynomial 71, [17, 43, 67], ⟨128, true, (2331/5000)⟩⟩]
def state24 : List Endpoint := [⟨128, true, (2331/5000)⟩, ⟨125, true, (47109/100000)⟩, ⟨146, false, (130023/250000)⟩, ⟨245, true, (161433/500000)⟩, ⟨235, true, (301157/1000000)⟩, ⟨18, true, (22729/62500)⟩, ⟨59, true, (9601/31250)⟩, ⟨15, true, (6989/25000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 72, [75, 74, 21], ⟨359, true, (381501/1000000)⟩⟩, ⟨.polynomial 73, [46, 26, 69], ⟨138, true, (376019/1000000)⟩⟩, ⟨.polynomial 74, [14, 42, 68], ⟨139, true, (186399/500000)⟩⟩, ⟨.polynomial 75, [26, 28, 68], ⟨378, true, (41061/125000)⟩⟩, ⟨.polynomial 76, [75, 19, 71], ⟨148, true, (41033/100000)⟩⟩, ⟨.polynomial 77, [25, 27, 74], ⟨156, true, (86499/250000)⟩⟩, ⟨.polynomial 78, [75, 72, 30], ⟨169, true, (36751/125000)⟩⟩, ⟨.polynomial 4, [100, 92, 15, 41, 69], ⟨28, true, (1711/12500)⟩⟩]
def state25 : List Endpoint := [⟨28, true, (1711/12500)⟩, ⟨169, true, (36751/125000)⟩, ⟨156, true, (86499/250000)⟩, ⟨148, true, (41033/100000)⟩, ⟨378, true, (41061/125000)⟩, ⟨139, true, (186399/500000)⟩, ⟨138, true, (376019/1000000)⟩, ⟨359, true, (381501/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 7, [101, 84, 56, 12, 71], ⟨123, true, (169977/1000000)⟩⟩, ⟨.polynomial 8, [0, 86, 93, 87, 60], ⟨234, true, (122329/1000000)⟩⟩, ⟨.polynomial 9, [0, 45, 92, 88, 69], ⟨346, true, (24233/200000)⟩⟩, ⟨.polynomial 93, [14, 43, 94, 83, 69], ⟨145, true, (25449/200000)⟩⟩, ⟨.polynomial 94, [88, 83, 24, 0, 66], ⟨157, true, (95117/1000000)⟩⟩, ⟨.polynomial 79, [91, 82, 58, 84, 15], ⟨137, true, (37947/250000)⟩⟩, ⟨.polynomial 15, [96, 8, 95, 49, 42], ⟨456, true, (71771/500000)⟩⟩, ⟨.polynomial 95, [84, 5, 38, 98, 1, 97, 52], ⟨136, true, (33713/200000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (33713/200000)⟩, ⟨456, true, (71771/500000)⟩, ⟨137, true, (37947/250000)⟩, ⟨157, true, (95117/1000000)⟩, ⟨145, true, (25449/200000)⟩, ⟨346, true, (24233/200000)⟩, ⟨234, true, (122329/1000000)⟩, ⟨123, true, (169977/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 96, [88, 32, 22, 98, 54, 97, 43], ⟨45, true, (100263/500000)⟩⟩, ⟨.polynomial 81, [12, 47, 15, 99, 94, 35, 71], ⟨268, true, (30463/250000)⟩⟩, ⟨.polynomial 25, [94, 98, 88, 28, 17, 60, 68], ⟨257, true, (110347/500000)⟩⟩, ⟨.polynomial 26, [54, 99, 88, 55, 90, 60, 74], ⟨467, true, (41599/250000)⟩⟩, ⟨.polynomial 83, [3, 6, 51, 68, 109, 98, 72], ⟨47, true, (77321/500000)⟩⟩, ⟨.polynomial 84, [91, 10, 18, 6, 20, 56, 73], ⟨469, true, (221493/1000000)⟩⟩, ⟨.polynomial 30, [31, 16, 61, 103, 114, 7, 81], ⟨56, true, (186337/1000000)⟩⟩, ⟨.polynomial 85, [18, 98, 21, 8, 100, 17, 77], ⟨568, true, (28461/200000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (28461/200000)⟩, ⟨56, true, (186337/1000000)⟩, ⟨469, true, (221493/1000000)⟩, ⟨47, true, (77321/500000)⟩, ⟨467, true, (41599/250000)⟩, ⟨257, true, (110347/500000)⟩, ⟨268, true, (30463/250000)⟩, ⟨45, true, (100263/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨568, true, (28461/200000)⟩, ⟨56, true, (186337/1000000)⟩, ⟨469, true, (221493/1000000)⟩, ⟨47, true, (77321/500000)⟩, ⟨467, true, (41599/250000)⟩, ⟨257, true, (110347/500000)⟩, ⟨268, true, (30463/250000)⟩, ⟨45, true, (100263/500000)⟩, ⟨136, true, (33713/200000)⟩, ⟨456, true, (71771/500000)⟩, ⟨137, true, (37947/250000)⟩, ⟨157, true, (95117/1000000)⟩, ⟨145, true, (25449/200000)⟩, ⟨346, true, (24233/200000)⟩, ⟨123, true, (169977/1000000)⟩, ⟨28, true, (1711/12500)⟩, ⟨169, true, (36751/125000)⟩, ⟨148, true, (41033/100000)⟩, ⟨378, true, (41061/125000)⟩, ⟨359, true, (381501/1000000)⟩, ⟨128, true, (2331/5000)⟩, ⟨125, true, (47109/100000)⟩, ⟨146, false, (130023/250000)⟩, ⟨245, true, (161433/500000)⟩, ⟨235, true, (301157/1000000)⟩, ⟨18, true, (22729/62500)⟩, ⟨15, true, (6989/25000)⟩, ⟨29, true, (340351/1000000)⟩, ⟨24, true, (342429/1000000)⟩, ⟨237, true, (157891/1000000)⟩, ⟨457, false, (121411/500000)⟩, ⟨267, true, (68741/500000)⟩, ⟨456, false, (30513/125000)⟩, ⟨126, true, (32559/125000)⟩, ⟨579, true, (7577/62500)⟩, ⟨569, true, (195501/1000000)⟩, ⟨567, true, (39859/250000)⟩, ⟨367, true, (10733/100000)⟩, ⟨689, true, (145713/1000000)⟩, ⟨245, false, (593053/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨89, false, (172931120681/200000000000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (540607/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 41, 42, 43, 45, 46, 47, 53, 57, 70, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 31, [23, 60, 72, 62, 73, 11, 32], ⟨127, true, (48669/250000)⟩⟩, ⟨.polynomial 33, [72, 26, 78, 21, 28, 59, 44], ⟨27, true, (81167/500000)⟩⟩, ⟨.polynomial 36, [84, 62, 28, 39, 44, 38, 47], ⟨67, true, (71373/500000)⟩⟩, ⟨.polynomial 39, [27, 19, 24, 68, 17, 38, 48], ⟨269, true, (3789/20000)⟩⟩, ⟨.polynomial 86, [28, 61, 71, 75, 18, 38, 53], ⟨379, true, (16917/125000)⟩⟩, ⟨.polynomial 41, [28, 62, 17, 76, 79, 39, 54], ⟨479, true, (37673/250000)⟩⟩, ⟨.polynomial 42, [4, 83, 77], ⟨29, true, (174167/500000)⟩⟩, ⟨.polynomial 43, [10, 86, 69], ⟨14, true, (170321/500000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (170321/500000)⟩, ⟨29, true, (174167/500000)⟩, ⟨479, true, (37673/250000)⟩, ⟨379, true, (16917/125000)⟩, ⟨269, true, (3789/20000)⟩, ⟨67, true, (71373/500000)⟩, ⟨27, true, (81167/500000)⟩, ⟨127, true, (48669/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 87, [11, 85, 2], ⟨49, true, (199167/500000)⟩⟩, ⟨.polynomial 97, [89, 88, 20], ⟨15, true, (281117/1000000)⟩⟩, ⟨.polynomial 46, [83, 82, 19], ⟨245, true, (164771/500000)⟩⟩, ⟨.polynomial 47, [62, 10, 73], ⟨247, false, (18309/31250)⟩⟩, ⟨.polynomial 98, [85, 43, 16], ⟨247, true, (198439/500000)⟩⟩, ⟨.polynomial 48, [86, 9, 15], ⟨249, true, (503943/1000000)⟩⟩, ⟨.polynomial 49, [13, 85, 71], ⟨129, true, (95169/250000)⟩⟩, ⟨.polynomial 51, [21, 11, 53], ⟨289, true, (91403/200000)⟩⟩]
def state29 : List Endpoint := [⟨289, true, (91403/200000)⟩, ⟨129, true, (95169/250000)⟩, ⟨249, true, (503943/1000000)⟩, ⟨247, true, (198439/500000)⟩, ⟨247, false, (18309/31250)⟩, ⟨245, true, (164771/500000)⟩, ⟨15, true, (281117/1000000)⟩, ⟨49, true, (199167/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 52, [29, 53, 20], ⟨347, true, (394891/1000000)⟩⟩, ⟨.polynomial 54, [79, 21, 77], ⟨146, true, (88099/250000)⟩⟩, ⟨.polynomial 56, [29, 54, 78], ⟨156, true, (347553/1000000)⟩⟩, ⟨.polynomial 99, [43, 58], ⟨234, true, (12657/100000)⟩⟩, ⟨.polynomial 91, [36, 42], ⟨149, true, (72267/500000)⟩⟩, ⟨.polynomial 60, [11], ⟨13, true, (281117/1000000)⟩⟩, ⟨.polynomial 61, [34], ⟨134, false, (174551/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 0,8, true⟩, [78, 94, 100, 21, 38, 75], ⟨78, false, (558519/1000000)⟩⟩]
def state30 : List Endpoint := [⟨78, false, (558519/1000000)⟩, ⟨134, false, (174551/200000)⟩, ⟨13, true, (281117/1000000)⟩, ⟨149, true, (72267/500000)⟩, ⟨234, true, (12657/100000)⟩, ⟨156, true, (347553/1000000)⟩, ⟨146, true, (88099/250000)⟩, ⟨347, true, (394891/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [79, 95, 101, 22, 31, 13, 87], ⟨457, true, (74721/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [80, 96, 102, 23, 101, 9], ⟨789, true, (188817/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [79, 26, 104, 27, 110, 50, 101], ⟨236, true, (28847/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 8,9, false⟩, [3, 83, 105, 24, 103, 1], ⟨689, true, (146999/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [79, 10, 61, 101, 79], ⟨126, false, (53521/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [80, 11, 62, 102, 79, 14], ⟨269, false, (189367/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,4, false⟩, [81, 12, 63, 103, 10, 99], ⟨346, true, (124941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [82, 13, 64, 104, 20, 43], ⟨456, true, (146483/1000000)⟩⟩]
def state31 : List Endpoint := [⟨456, true, (146483/1000000)⟩, ⟨346, true, (124941/1000000)⟩, ⟨269, false, (189367/500000)⟩, ⟨126, false, (53521/125000)⟩, ⟨689, true, (146999/1000000)⟩, ⟨236, true, (28847/250000)⟩, ⟨789, true, (188817/1000000)⟩, ⟨457, true, (74721/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [83, 14, 65, 105, 81, 73], ⟨156, false, (117807/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [21, 37, 64, 106, 108, 101, 51], ⟨368, true, (130379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [82, 34, 40, 106, 105, 68, 8], ⟨679, true, (109141/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [82, 92, 106, 34, 59, 102, 54], ⟨357, true, (24803/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [83, 93, 107, 35, 9, 44, 101], ⟨367, true, (109707/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [84, 94, 108, 36, 109, 18, 72], ⟨567, true, (86507/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [15, 20, 46, 7, 57, 101, 99], ⟨569, true, (209489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [16, 101, 49, 22, 16], ⟨347, false, (627967/1000000)⟩⟩]
def state32 : List Endpoint := [⟨347, false, (627967/1000000)⟩, ⟨569, true, (209489/1000000)⟩, ⟨567, true, (86507/500000)⟩, ⟨367, true, (109707/1000000)⟩, ⟨357, true, (24803/62500)⟩, ⟨679, true, (109141/1000000)⟩, ⟨368, true, (130379/1000000)⟩, ⟨156, false, (117807/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨347, false, (627967/1000000)⟩, ⟨569, true, (209489/1000000)⟩, ⟨567, true, (86507/500000)⟩, ⟨367, true, (109707/1000000)⟩, ⟨357, true, (24803/62500)⟩, ⟨679, true, (109141/1000000)⟩, ⟨368, true, (130379/1000000)⟩, ⟨156, false, (117807/200000)⟩, ⟨456, true, (146483/1000000)⟩, ⟨346, true, (124941/1000000)⟩, ⟨269, false, (189367/500000)⟩, ⟨126, false, (53521/125000)⟩, ⟨689, true, (146999/1000000)⟩, ⟨236, true, (28847/250000)⟩, ⟨457, true, (74721/500000)⟩, ⟨134, false, (174551/200000)⟩, ⟨13, true, (281117/1000000)⟩, ⟨149, true, (72267/500000)⟩, ⟨234, true, (12657/100000)⟩, ⟨146, true, (88099/250000)⟩, ⟨347, true, (394891/1000000)⟩, ⟨249, true, (503943/1000000)⟩, ⟨247, true, (198439/500000)⟩, ⟨247, false, (18309/31250)⟩, ⟨49, true, (199167/500000)⟩, ⟨14, true, (170321/500000)⟩, ⟨29, true, (174167/500000)⟩, ⟨379, true, (16917/125000)⟩, ⟨269, true, (3789/20000)⟩, ⟨127, true, (48669/250000)⟩, ⟨469, true, (221493/1000000)⟩, ⟨47, true, (77321/500000)⟩, ⟨467, true, (41599/250000)⟩, ⟨257, true, (110347/500000)⟩, ⟨268, true, (30463/250000)⟩, ⟨136, true, (33713/200000)⟩, ⟨137, true, (37947/250000)⟩, ⟨145, true, (25449/200000)⟩, ⟨123, true, (169977/1000000)⟩, ⟨148, true, (41033/100000)⟩, ⟨359, true, (381501/1000000)⟩, ⟨146, false, (130023/250000)⟩, ⟨235, true, (301157/1000000)⟩, ⟨24, true, (342429/1000000)⟩, ⟨237, true, (157891/1000000)⟩, ⟨457, false, (121411/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 26, 27, 28, 31, 32, 33, 35, 36, 39, 42, 43, 44, 45, 46, 48, 50, 52, 54, 57, 59, 62, 64, 68, 69, 70, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,5, true⟩, [15, 66, 36, 20, 74, 50], ⟨357, false, (151743/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [16, 67, 37, 21, 72, 38], ⟨157, true, (48041/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [17, 68, 38, 22, 42, 69, 67], ⟨579, true, (61871/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [3, 35, 6, 12, 19, 28, 86], ⟨16, true, (186109/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [4, 36, 7, 13, 42, 82, 33], ⟨126, true, (133219/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,5, true⟩, [5, 37, 8, 14, 79, 4], ⟨356, false, (79523/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [6, 38, 9, 15, 52, 51], ⟨456, false, (59993/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [58, 37, 76, 16, 94, 50, 33], ⟨26, true, (80483/500000)⟩⟩]
def state33 : List Endpoint := [⟨26, true, (80483/500000)⟩, ⟨456, false, (59993/250000)⟩, ⟨356, false, (79523/250000)⟩, ⟨126, true, (133219/500000)⟩, ⟨16, true, (186109/1000000)⟩, ⟨579, true, (61871/500000)⟩, ⟨157, true, (48041/500000)⟩, ⟨357, false, (151743/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [59, 38, 77, 17, 52, 30, 83], ⟨267, true, (145589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [59, 7, 45, 13, 81, 77, 48], ⟨478, true, (118541/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [51, 74, 42, 76, 35, 6], ⟨17, true, (9419/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [52, 75, 43, 77, 85, 61, 5], ⟨357, false, (297901/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [53, 76, 44, 78, 85, 47], ⟨137, true, (154239/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [54, 77, 45, 79, 60, 6], ⟨457, false, (59869/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [21, 78, 16, 12, 56, 52, 27], ⟨237, true, (10047/62500)⟩⟩, ⟨.polynomial 64, [7, 100, 92], ⟨24, true, (173483/500000)⟩⟩]
def state34 : List Endpoint := [⟨24, true, (173483/500000)⟩, ⟨237, true, (10047/62500)⟩, ⟨457, false, (59869/250000)⟩, ⟨137, true, (154239/1000000)⟩, ⟨357, false, (297901/500000)⟩, ⟨17, true, (9419/100000)⟩, ⟨478, true, (118541/500000)⟩, ⟨267, true, (145589/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 100, [47, 5, 82], ⟨14, true, (42729/125000)⟩⟩, ⟨.polynomial 66, [101, 98, 14], ⟨59, true, (154871/500000)⟩⟩, ⟨.polynomial 67, [14, 100, 81], ⟨18, true, (372109/1000000)⟩⟩, ⟨.polynomial 68, [32, 95, 89], ⟨235, true, (75347/250000)⟩⟩, ⟨.polynomial 69, [97, 96, 28], ⟨245, true, (332483/1000000)⟩⟩, ⟨.polynomial 0, [98, 16, 40], ⟨124, true, (355917/500000)⟩⟩, ⟨.polynomial 0, [78, 99, 17], ⟨146, false, (257063/500000)⟩⟩, ⟨.polynomial 70, [56, 52, 21], ⟨125, true, (127863/250000)⟩⟩]
def state35 : List Endpoint := [⟨125, true, (127863/250000)⟩, ⟨146, false, (257063/500000)⟩, ⟨124, true, (355917/500000)⟩, ⟨245, true, (332483/1000000)⟩, ⟨235, true, (75347/250000)⟩, ⟨18, true, (372109/1000000)⟩, ⟨59, true, (154871/500000)⟩, ⟨14, true, (42729/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 71, [19, 58, 87], ⟨128, true, (48129/100000)⟩⟩, ⟨.polynomial 72, [95, 94, 26], ⟨359, true, (395489/1000000)⟩⟩, ⟨.polynomial 73, [61, 32, 89], ⟨138, true, (48993/125000)⟩⟩, ⟨.polynomial 74, [14, 54, 88], ⟨139, true, (15303/40000)⟩⟩, ⟨.polynomial 75, [31, 34, 88], ⟨378, true, (166543/500000)⟩⟩, ⟨.polynomial 76, [95, 19, 91], ⟨148, true, (211541/500000)⟩⟩, ⟨.polynomial 77, [28, 32, 94], ⟨156, true, (22631/62500)⟩⟩, ⟨.polynomial 78, [95, 92, 36], ⟨169, true, (295141/1000000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (295141/1000000)⟩, ⟨156, true, (22631/62500)⟩, ⟨148, true, (211541/500000)⟩, ⟨378, true, (166543/500000)⟩, ⟨139, true, (15303/40000)⟩, ⟨138, true, (48993/125000)⟩, ⟨359, true, (395489/1000000)⟩, ⟨128, true, (48129/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨169, true, (295141/1000000)⟩, ⟨156, true, (22631/62500)⟩, ⟨148, true, (211541/500000)⟩, ⟨378, true, (166543/500000)⟩, ⟨139, true, (15303/40000)⟩, ⟨138, true, (48993/125000)⟩, ⟨359, true, (395489/1000000)⟩, ⟨128, true, (48129/100000)⟩, ⟨125, true, (127863/250000)⟩, ⟨146, false, (257063/500000)⟩, ⟨124, true, (355917/500000)⟩, ⟨245, true, (332483/1000000)⟩, ⟨235, true, (75347/250000)⟩, ⟨18, true, (372109/1000000)⟩, ⟨59, true, (154871/500000)⟩, ⟨14, true, (42729/125000)⟩, ⟨24, true, (173483/500000)⟩, ⟨237, true, (10047/62500)⟩, ⟨457, false, (59869/250000)⟩, ⟨137, true, (154239/1000000)⟩, ⟨357, false, (297901/500000)⟩, ⟨267, true, (145589/1000000)⟩, ⟨26, true, (80483/500000)⟩, ⟨456, false, (59993/250000)⟩, ⟨16, true, (186109/1000000)⟩, ⟨579, true, (61871/500000)⟩, ⟨569, true, (209489/1000000)⟩, ⟨567, true, (86507/500000)⟩, ⟨367, true, (109707/1000000)⟩, ⟨269, false, (189367/500000)⟩, ⟨126, false, (53521/125000)⟩, ⟨689, true, (146999/1000000)⟩, ⟨236, true, (28847/250000)⟩, ⟨457, true, (74721/500000)⟩, ⟨134, false, (174551/200000)⟩, ⟨13, true, (281117/1000000)⟩, ⟨149, true, (72267/500000)⟩, ⟨234, true, (12657/100000)⟩, ⟨146, true, (88099/250000)⟩, ⟨249, true, (503943/1000000)⟩, ⟨247, false, (18309/31250)⟩, ⟨49, true, (199167/500000)⟩, ⟨29, true, (174167/500000)⟩, ⟨269, true, (3789/20000)⟩, ⟨127, true, (48669/250000)⟩, ⟨136, true, (33713/200000)⟩, ⟨145, true, (25449/200000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 28, 29, 33, 34, 35, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 58, 60, 61, 67, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118, 119] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 7, [85, 71, 35, 12, 59], ⟨123, true, (170781/1000000)⟩⟩, ⟨.polynomial 101, [58, 24, 78, 47, 39], ⟨245, false, (561293/1000000)⟩⟩, ⟨.polynomial 93, [13, 38, 12, 69, 58], ⟨145, true, (133571/1000000)⟩⟩, ⟨.polynomial 102, [18, 67, 27, 69, 12], ⟨17, true, (47749/500000)⟩⟩, ⟨.polynomial 94, [75, 70, 23, 1, 38], ⟨157, true, (97557/1000000)⟩⟩, ⟨.polynomial 79, [78, 69, 50, 71, 14], ⟨137, true, (39007/250000)⟩⟩, ⟨.polynomial 103, [38, 44, 83, 51, 36], ⟨346, true, (131581/1000000)⟩⟩, ⟨.polynomial 15, [84, 8, 83, 45, 30], ⟨126, true, (276897/1000000)⟩⟩]
def state37 : List Endpoint := [⟨126, true, (276897/1000000)⟩, ⟨346, true, (131581/1000000)⟩, ⟨137, true, (39007/250000)⟩, ⟨157, true, (97557/1000000)⟩, ⟨17, true, (47749/500000)⟩, ⟨145, true, (133571/1000000)⟩, ⟨245, false, (561293/1000000)⟩, ⟨123, true, (170781/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 15, [85, 9, 84, 46, 38], ⟨456, true, (15519/100000)⟩⟩, ⟨.polynomial 95, [73, 46, 37, 19, 3, 86, 49], ⟨136, true, (44537/250000)⟩⟩, ⟨.polynomial 96, [77, 32, 24, 87, 51, 86, 39], ⟨45, true, (213397/1000000)⟩⟩, ⟨.polynomial 81, [13, 43, 16, 88, 83, 3, 45], ⟨268, true, (127207/1000000)⟩⟩, ⟨.polynomial 25, [83, 87, 77, 29, 18, 56, 62], ⟨257, true, (229111/1000000)⟩⟩, ⟨.polynomial 26, [51, 88, 77, 52, 79, 56, 66], ⟨467, true, (89187/500000)⟩⟩, ⟨.polynomial 83, [3, 8, 47, 49, 96, 87, 65], ⟨47, true, (32001/200000)⟩⟩, ⟨.polynomial 84, [80, 8, 19, 6, 21, 53, 66], ⟨469, true, (120693/500000)⟩⟩]
def state38 : List Endpoint := [⟨469, true, (120693/500000)⟩, ⟨47, true, (32001/200000)⟩, ⟨467, true, (89187/500000)⟩, ⟨257, true, (229111/1000000)⟩, ⟨268, true, (127207/1000000)⟩, ⟨45, true, (213397/1000000)⟩, ⟨136, true, (44537/250000)⟩, ⟨456, true, (15519/100000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 30, [32, 17, 31, 92, 100, 7, 73], ⟨56, true, (49183/250000)⟩⟩, ⟨.polynomial 85, [19, 87, 22, 8, 89, 18, 51], ⟨568, true, (153361/1000000)⟩⟩, ⟨.polynomial 31, [29, 82, 94, 84, 95, 13, 41], ⟨127, true, (202701/1000000)⟩⟩, ⟨.polynomial 33, [94, 32, 99, 26, 61, 81, 68], ⟨27, true, (83353/500000)⟩⟩, ⟨.polynomial 39, [32, 20, 28, 89, 19, 46, 71], ⟨269, true, (98563/500000)⟩⟩, ⟨.polynomial 86, [33, 82, 92, 96, 20, 46, 76], ⟨379, true, (135991/1000000)⟩⟩, ⟨.polynomial 41, [33, 83, 19, 97, 32, 47, 77], ⟨479, true, (39297/250000)⟩⟩, ⟨.polynomial 42, [3, 103, 98], ⟨29, true, (176353/500000)⟩⟩]
def state39 : List Endpoint := [⟨29, true, (176353/500000)⟩, ⟨479, true, (39297/250000)⟩, ⟨379, true, (135991/1000000)⟩, ⟨269, true, (98563/500000)⟩, ⟨27, true, (83353/500000)⟩, ⟨127, true, (202701/1000000)⟩, ⟨568, true, (153361/1000000)⟩, ⟨56, true, (49183/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 43, [9, 20, 90], ⟨14, true, (348503/1000000)⟩⟩, ⟨.polynomial 87, [10, 105, 2], ⟨49, true, (410193/1000000)⟩⟩, ⟨.polynomial 97, [108, 22, 21], ⟨15, true, (57211/200000)⟩⟩, ⟨.polynomial 46, [104, 103, 18], ⟨245, true, (34119/100000)⟩⟩, ⟨.polynomial 88, [105, 20, 66], ⟨124, true, (722293/1000000)⟩⟩, ⟨.polynomial 88, [86, 106, 21], ⟨146, false, (503667/1000000)⟩⟩, ⟨.polynomial 47, [87, 11, 96], ⟨247, false, (577863/1000000)⟩⟩, ⟨.polynomial 98, [108, 52, 17], ⟨247, true, (416963/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (416963/1000000)⟩, ⟨247, false, (577863/1000000)⟩, ⟨146, false, (503667/1000000)⟩, ⟨124, true, (722293/1000000)⟩, ⟨245, true, (34119/100000)⟩, ⟨15, true, (57211/200000)⟩, ⟨49, true, (410193/1000000)⟩, ⟨14, true, (348503/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨247, true, (416963/1000000)⟩, ⟨247, false, (577863/1000000)⟩, ⟨146, false, (503667/1000000)⟩, ⟨124, true, (722293/1000000)⟩, ⟨245, true, (34119/100000)⟩, ⟨15, true, (57211/200000)⟩, ⟨49, true, (410193/1000000)⟩, ⟨14, true, (348503/1000000)⟩, ⟨29, true, (176353/500000)⟩, ⟨379, true, (135991/1000000)⟩, ⟨269, true, (98563/500000)⟩, ⟨27, true, (83353/500000)⟩, ⟨127, true, (202701/1000000)⟩, ⟨568, true, (153361/1000000)⟩, ⟨56, true, (49183/250000)⟩, ⟨469, true, (120693/500000)⟩, ⟨47, true, (32001/200000)⟩, ⟨467, true, (89187/500000)⟩, ⟨257, true, (229111/1000000)⟩, ⟨268, true, (127207/1000000)⟩, ⟨45, true, (213397/1000000)⟩, ⟨136, true, (44537/250000)⟩, ⟨126, true, (276897/1000000)⟩, ⟨346, true, (131581/1000000)⟩, ⟨137, true, (39007/250000)⟩, ⟨157, true, (97557/1000000)⟩, ⟨17, true, (47749/500000)⟩, ⟨145, true, (133571/1000000)⟩, ⟨245, false, (561293/1000000)⟩, ⟨123, true, (170781/1000000)⟩, ⟨169, true, (295141/1000000)⟩, ⟨148, true, (211541/500000)⟩, ⟨378, true, (166543/500000)⟩, ⟨359, true, (395489/1000000)⟩, ⟨235, true, (75347/250000)⟩, ⟨24, true, (173483/500000)⟩, ⟨237, true, (10047/62500)⟩, ⟨457, false, (59869/250000)⟩, ⟨357, false, (297901/500000)⟩, ⟨267, true, (145589/1000000)⟩, ⟨579, true, (61871/500000)⟩, ⟨569, true, (209489/1000000)⟩, ⟨567, true, (86507/500000)⟩, ⟨367, true, (109707/1000000)⟩, ⟨689, true, (146999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨258, false, (382584895231/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 38, 44, 48, 49, 50, 52, 53, 57, 58, 59, 60, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [75, 10, 15], ⟨249, true, (66439/125000)⟩⟩, ⟨.polynomial 49, [13, 74, 60], ⟨129, true, (388701/1000000)⟩⟩, ⟨.polynomial 51, [21, 12, 46], ⟨289, true, (117833/250000)⟩⟩, ⟨.polynomial 52, [26, 46, 20], ⟨347, true, (209831/500000)⟩⟩, ⟨.polynomial 54, [68, 21, 66], ⟨146, true, (182187/500000)⟩⟩, ⟨.polynomial 56, [30, 47, 67], ⟨156, true, (363571/1000000)⟩⟩, ⟨.polynomial 99, [40, 34], ⟨234, true, (17003/125000)⟩⟩, ⟨.polynomial 91, [37, 9], ⟨149, true, (14983/100000)⟩⟩]
def state41 : List Endpoint := [⟨149, true, (14983/100000)⟩, ⟨234, true, (17003/125000)⟩, ⟨156, true, (363571/1000000)⟩, ⟨146, true, (182187/500000)⟩, ⟨347, true, (209831/500000)⟩, ⟨289, true, (117833/250000)⟩, ⟨129, true, (388701/1000000)⟩, ⟨249, true, (66439/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [13], ⟨13, true, (57211/200000)⟩⟩, ⟨.polynomial 61, [36], ⟨134, false, (866429/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [68, 83, 88, 21, 30, 14, 75], ⟨457, true, (19183/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 8,9, false⟩, [69, 84, 89, 22, 88, 8], ⟨789, true, (38233/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [68, 25, 91, 26, 95, 46, 88], ⟨236, true, (115413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [68, 8, 35, 88, 68], ⟨126, false, (41619/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [69, 9, 36, 89, 68, 12], ⟨269, false, (366151/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,5, false⟩, [70, 10, 37, 90, 19, 42], ⟨456, true, (78267/500000)⟩⟩]
def state42 : List Endpoint := [⟨456, true, (78267/500000)⟩, ⟨269, false, (366151/1000000)⟩, ⟨126, false, (41619/100000)⟩, ⟨236, true, (115413/1000000)⟩, ⟨789, true, (38233/200000)⟩, ⟨457, true, (19183/125000)⟩, ⟨134, false, (866429/1000000)⟩, ⟨13, true, (57211/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [71, 11, 38, 91, 69, 62], ⟨156, false, (579067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 3,8, false⟩, [18, 34, 56, 92, 93, 87, 49], ⟨368, true, (65819/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 7,9, true⟩, [70, 31, 37, 92, 91, 58, 6], ⟨679, true, (110041/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [70, 78, 92, 31, 53, 88, 52], ⟨357, true, (50417/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [71, 79, 93, 32, 7, 41, 87], ⟨367, true, (55673/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [72, 80, 94, 33, 95, 15, 62], ⟨567, true, (36491/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [12, 17, 43, 45, 12], ⟨346, false, (323907/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [13, 18, 44, 46, 56, 88, 86], ⟨569, true, (22021/100000)⟩⟩]
def state43 : List Endpoint := [⟨569, true, (22021/100000)⟩, ⟨346, false, (323907/1000000)⟩, ⟨567, true, (36491/200000)⟩, ⟨367, true, (55673/500000)⟩, ⟨357, true, (50417/125000)⟩, ⟨679, true, (110041/1000000)⟩, ⟨368, true, (65819/500000)⟩, ⟨156, false, (579067/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [14, 88, 48, 20, 14], ⟨347, false, (617401/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [15, 89, 49, 21, 94, 52], ⟨157, true, (19709/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [16, 90, 50, 22, 59, 91, 89], ⟨579, true, (31367/250000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [2, 44, 6, 50, 18, 34, 53], ⟨16, true, (9809/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [3, 45, 7, 51, 57, 31, 40], ⟨126, true, (138523/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,5, true⟩, [4, 46, 8, 52, 101, 67], ⟨356, false, (293499/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [5, 47, 9, 53, 75, 67], ⟨456, false, (236637/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,2, false⟩, [81, 46, 98, 54, 114, 66, 39], ⟨26, true, (164287/1000000)⟩⟩]
def state44 : List Endpoint := [⟨26, true, (164287/1000000)⟩, ⟨456, false, (236637/1000000)⟩, ⟨356, false, (293499/1000000)⟩, ⟨126, true, (138523/500000)⟩, ⟨16, true, (9809/50000)⟩, ⟨579, true, (31367/250000)⟩, ⟨157, true, (19709/200000)⟩, ⟨347, false, (617401/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [82, 47, 99, 55, 68, 32, 105], ⟨267, true, (75169/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [82, 7, 57, 13, 103, 99, 64], ⟨478, true, (122661/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [36, 96, 51, 98, 41, 6], ⟨17, true, (100573/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [37, 97, 52, 99, 39, 88, 109], ⟨257, false, (447171/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [38, 98, 53, 100, 26, 13], ⟨347, false, (606273/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [39, 99, 54, 101, 109, 86, 7], ⟨357, false, (145547/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [40, 100, 55, 102, 109, 59], ⟨137, true, (80519/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [41, 101, 56, 103, 85, 8], ⟨457, false, (236691/1000000)⟩⟩]
def state45 : List Endpoint := [⟨457, false, (236691/1000000)⟩, ⟨137, true, (80519/500000)⟩, ⟨357, false, (145547/250000)⟩, ⟨347, false, (606273/1000000)⟩, ⟨257, false, (447171/1000000)⟩, ⟨17, true, (100573/1000000)⟩, ⟨478, true, (122661/500000)⟩, ⟨267, true, (75169/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨457, false, (236691/1000000)⟩, ⟨137, true, (80519/500000)⟩, ⟨357, false, (145547/250000)⟩, ⟨347, false, (606273/1000000)⟩, ⟨257, false, (447171/1000000)⟩, ⟨17, true, (100573/1000000)⟩, ⟨478, true, (122661/500000)⟩, ⟨267, true, (75169/500000)⟩, ⟨26, true, (164287/1000000)⟩, ⟨456, false, (236637/1000000)⟩, ⟨126, true, (138523/500000)⟩, ⟨16, true, (9809/50000)⟩, ⟨579, true, (31367/250000)⟩, ⟨157, true, (19709/200000)⟩, ⟨569, true, (22021/100000)⟩, ⟨567, true, (36491/200000)⟩, ⟨367, true, (55673/500000)⟩, ⟨357, true, (50417/125000)⟩, ⟨679, true, (110041/1000000)⟩, ⟨368, true, (65819/500000)⟩, ⟨156, false, (579067/1000000)⟩, ⟨456, true, (78267/500000)⟩, ⟨269, false, (366151/1000000)⟩, ⟨126, false, (41619/100000)⟩, ⟨236, true, (115413/1000000)⟩, ⟨457, true, (19183/125000)⟩, ⟨134, false, (866429/1000000)⟩, ⟨13, true, (57211/200000)⟩, ⟨149, true, (14983/100000)⟩, ⟨234, true, (17003/125000)⟩, ⟨146, true, (182187/500000)⟩, ⟨249, true, (66439/125000)⟩, ⟨247, false, (577863/1000000)⟩, ⟨49, true, (410193/1000000)⟩, ⟨29, true, (176353/500000)⟩, ⟨379, true, (135991/1000000)⟩, ⟨269, true, (98563/500000)⟩, ⟨127, true, (202701/1000000)⟩, ⟨47, true, (32001/200000)⟩, ⟨467, true, (89187/500000)⟩, ⟨257, true, (229111/1000000)⟩, ⟨268, true, (127207/1000000)⟩, ⟨136, true, (44537/250000)⟩, ⟨145, true, (133571/1000000)⟩, ⟨123, true, (170781/1000000)⟩, ⟨235, true, (75347/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨139, false, (5335974689/7812500000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 39, 41, 46, 48, 49, 50, 52, 56, 57, 58, 59, 61, 67, 69, 74, 85, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [20, 61, 15, 13, 45, 44, 24], ⟨237, true, (81363/500000)⟩⟩, ⟨.polynomial 64, [9, 79, 74], ⟨24, true, (350287/1000000)⟩⟩, ⟨.polynomial 100, [40, 7, 65], ⟨14, true, (176789/500000)⟩⟩, ⟨.polynomial 66, [80, 78, 15], ⟨59, true, (77867/250000)⟩⟩, ⟨.polynomial 67, [15, 80, 64], ⟨18, true, (19109/50000)⟩⟩, ⟨.polynomial 68, [29, 77, 71], ⟨235, true, (301413/1000000)⟩⟩, ⟨.polynomial 69, [79, 78, 27], ⟨245, true, (171267/500000)⟩⟩, ⟨.polynomial 0, [80, 17, 37], ⟨124, true, (36721/50000)⟩⟩]
def state46 : List Endpoint := [⟨124, true, (36721/50000)⟩, ⟨245, true, (171267/500000)⟩, ⟨235, true, (301413/1000000)⟩, ⟨18, true, (19109/50000)⟩, ⟨59, true, (77867/250000)⟩, ⟨14, true, (176789/500000)⟩, ⟨24, true, (350287/1000000)⟩, ⟨237, true, (81363/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 0, [62, 81, 18], ⟨146, false, (251759/500000)⟩⟩, ⟨.polynomial 104, [82, 16, 48], ⟨247, true, (26357/62500)⟩⟩, ⟨.polynomial 70, [50, 47, 23], ⟨125, true, (530357/1000000)⟩⟩, ⟨.polynomial 71, [21, 52, 71], ⟨128, true, (497253/1000000)⟩⟩, ⟨.polynomial 72, [78, 77, 26], ⟨359, true, (40621/100000)⟩⟩, ⟨.polynomial 73, [55, 32, 73], ⟨138, true, (201393/500000)⟩⟩, ⟨.polynomial 74, [15, 49, 72], ⟨139, true, (390029/1000000)⟩⟩, ⟨.polynomial 76, [78, 21, 74], ⟨148, true, (215661/500000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (215661/500000)⟩, ⟨139, true, (390029/1000000)⟩, ⟨138, true, (201393/500000)⟩, ⟨359, true, (40621/100000)⟩, ⟨128, true, (497253/1000000)⟩, ⟨125, true, (530357/1000000)⟩, ⟨247, true, (26357/62500)⟩, ⟨146, false, (251759/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 77, [29, 31, 77], ⟨156, true, (187/500)⟩⟩, ⟨.polynomial 78, [78, 75, 35], ⟨169, true, (296041/1000000)⟩⟩, ⟨.polynomial 7, [98, 85, 45, 12, 74], ⟨123, true, (43123/250000)⟩⟩, ⟨.polynomial 101, [73, 28, 92, 62, 49], ⟨245, false, (533231/1000000)⟩⟩, ⟨.polynomial 93, [13, 48, 12, 84, 73], ⟨145, true, (27969/200000)⟩⟩, ⟨.polynomial 102, [18, 82, 32, 84, 12], ⟨17, true, (5077/50000)⟩⟩, ⟨.polynomial 79, [91, 83, 64, 85, 13], ⟨137, true, (80543/500000)⟩⟩, ⟨.polynomial 103, [47, 53, 96, 65, 46], ⟨346, true, (35213/250000)⟩⟩]
def state48 : List Endpoint := [⟨346, true, (35213/250000)⟩, ⟨137, true, (80543/500000)⟩, ⟨17, true, (5077/50000)⟩, ⟨145, true, (27969/200000)⟩, ⟨245, false, (533231/1000000)⟩, ⟨123, true, (43123/250000)⟩, ⟨169, true, (296041/1000000)⟩, ⟨156, true, (187/500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 15, [97, 7, 96, 54, 33], ⟨126, true, (145093/500000)⟩⟩, ⟨.polynomial 15, [98, 8, 97, 55, 48], ⟨456, true, (164993/1000000)⟩⟩, ⟨.polynomial 105, [43, 89, 3, 51, 29], ⟨157, true, (20529/200000)⟩⟩, ⟨.polynomial 95, [88, 56, 43, 19, 4, 100, 59], ⟨136, true, (11833/62500)⟩⟩, ⟨.polynomial 96, [92, 36, 24, 101, 61, 100, 50], ⟨45, true, (9001/40000)⟩⟩, ⟨.polynomial 25, [96, 100, 91, 28, 16, 66, 77], ⟨257, true, (29651/125000)⟩⟩, ⟨.polynomial 106, [9, 101, 92, 20, 94, 67, 34], ⟨149, true, (31789/200000)⟩⟩, ⟨.polynomial 26, [61, 102, 92, 62, 94, 67, 82], ⟨467, true, (46607/250000)⟩⟩]
def state49 : List Endpoint := [⟨467, true, (46607/250000)⟩, ⟨149, true, (31789/200000)⟩, ⟨257, true, (29651/125000)⟩, ⟨45, true, (9001/40000)⟩, ⟨136, true, (11833/62500)⟩, ⟨157, true, (20529/200000)⟩, ⟨456, true, (164993/1000000)⟩, ⟨126, true, (145093/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨467, true, (46607/250000)⟩, ⟨149, true, (31789/200000)⟩, ⟨257, true, (29651/125000)⟩, ⟨45, true, (9001/40000)⟩, ⟨136, true, (11833/62500)⟩, ⟨157, true, (20529/200000)⟩, ⟨456, true, (164993/1000000)⟩, ⟨126, true, (145093/500000)⟩, ⟨346, true, (35213/250000)⟩, ⟨137, true, (80543/500000)⟩, ⟨17, true, (5077/50000)⟩, ⟨145, true, (27969/200000)⟩, ⟨245, false, (533231/1000000)⟩, ⟨123, true, (43123/250000)⟩, ⟨169, true, (296041/1000000)⟩, ⟨156, true, (187/500)⟩, ⟨148, true, (215661/500000)⟩, ⟨139, true, (390029/1000000)⟩, ⟨138, true, (201393/500000)⟩, ⟨359, true, (40621/100000)⟩, ⟨128, true, (497253/1000000)⟩, ⟨125, true, (530357/1000000)⟩, ⟨124, true, (36721/50000)⟩, ⟨245, true, (171267/500000)⟩, ⟨235, true, (301413/1000000)⟩, ⟨18, true, (19109/50000)⟩, ⟨14, true, (176789/500000)⟩, ⟨24, true, (350287/1000000)⟩, ⟨237, true, (81363/500000)⟩, ⟨457, false, (236691/1000000)⟩, ⟨357, false, (145547/250000)⟩, ⟨267, true, (75169/500000)⟩, ⟨456, false, (236637/1000000)⟩, ⟨579, true, (31367/250000)⟩, ⟨569, true, (22021/100000)⟩, ⟨567, true, (36491/200000)⟩, ⟨367, true, (55673/500000)⟩, ⟨457, true, (19183/125000)⟩, ⟨134, false, (866429/1000000)⟩, ⟨13, true, (57211/200000)⟩, ⟨146, true, (182187/500000)⟩, ⟨29, true, (176353/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (134081357093/200000000000)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨58, false, (6917258961/8000000000)⟩, ⟨35, false, (34961/40000)⟩, ⟨29, false, (283460456567/500000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 29, 30, 31, 32, 34, 39, 41, 44, 46, 47, 48, 57, 58, 59, 62, 66, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 83, [3, 9, 37, 39, 71, 63, 44], ⟨47, true, (165543/1000000)⟩⟩, ⟨.polynomial 84, [57, 9, 18, 7, 20, 41, 45], ⟨469, true, (6449/25000)⟩⟩, ⟨.polynomial 30, [29, 17, 28, 68, 74, 8, 51], ⟨56, true, (25647/125000)⟩⟩, ⟨.polynomial 85, [19, 63, 21, 9, 65, 18, 41], ⟨568, true, (81571/500000)⟩⟩, ⟨.polynomial 31, [27, 59, 70, 61, 71, 9, 36], ⟨127, true, (52877/250000)⟩⟩, ⟨.polynomial 33, [70, 30, 74, 25, 46, 59, 48], ⟨27, true, (42731/250000)⟩⟩, ⟨.polynomial 39, [30, 20, 27, 65, 19, 40, 50], ⟨269, true, (201983/1000000)⟩⟩, ⟨.polynomial 86, [31, 60, 68, 72, 20, 40, 54], ⟨379, true, (136603/1000000)⟩⟩]
def state50 : List Endpoint := [⟨379, true, (136603/1000000)⟩, ⟨269, true, (201983/1000000)⟩, ⟨27, true, (42731/250000)⟩, ⟨127, true, (52877/250000)⟩, ⟨568, true, (81571/500000)⟩, ⟨56, true, (25647/125000)⟩, ⟨469, true, (6449/25000)⟩, ⟨47, true, (165543/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 41, [31, 61, 19, 73, 30, 41, 55], ⟨479, true, (81931/500000)⟩⟩, ⟨.polynomial 43, [8, 19, 66], ⟨14, true, (360083/1000000)⟩⟩, ⟨.polynomial 97, [81, 20, 15], ⟨15, true, (59437/200000)⟩⟩, ⟨.polynomial 46, [78, 77, 17], ⟨245, true, (350993/1000000)⟩⟩, ⟨.polynomial 88, [61, 79, 19], ⟨146, false, (245189/500000)⟩⟩, ⟨.polynomial 47, [62, 8, 70], ⟨247, false, (17783/31250)⟩⟩, ⟨.polynomial 98, [81, 45, 14], ⟨247, true, (214883/500000)⟩⟩, ⟨.polynomial 48, [82, 8, 13], ⟨249, true, (552943/1000000)⟩⟩]
def state51 : List Endpoint := [⟨249, true, (552943/1000000)⟩, ⟨247, true, (214883/500000)⟩, ⟨247, false, (17783/31250)⟩, ⟨146, false, (245189/500000)⟩, ⟨245, true, (350993/1000000)⟩, ⟨15, true, (59437/200000)⟩, ⟨14, true, (360083/1000000)⟩, ⟨479, true, (81931/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 107, [18, 11, 21], ⟨125, true, (551361/1000000)⟩⟩, ⟨.polynomial 108, [25, 21, 57], ⟨134, true, (347277/500000)⟩⟩, ⟨.polynomial 52, [26, 54, 18], ⟨347, true, (219313/500000)⟩⟩, ⟨.polynomial 54, [76, 19, 74], ⟨146, true, (93107/250000)⟩⟩, ⟨.polynomial 54, [7, 77, 75], ⟨467, false, (152189/500000)⟩⟩, ⟨.polynomial 56, [26, 56, 76], ⟨156, true, (3781/10000)⟩⟩, ⟨.polynomial 99, [46, 34], ⟨234, true, (144303/1000000)⟩⟩, ⟨.polynomial 60, [12], ⟨13, true, (59437/200000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (59437/200000)⟩, ⟨234, true, (144303/1000000)⟩, ⟨156, true, (3781/10000)⟩, ⟨467, false, (152189/500000)⟩, ⟨146, true, (93107/250000)⟩, ⟨347, true, (219313/500000)⟩, ⟨134, true, (347277/500000)⟩, ⟨125, true, (551361/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 61, [35], ⟨134, false, (172031/200000)⟩⟩, ⟨.polynomial 61, [7], ⟨145, false, (152723/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 7, 4,5, false⟩, [78, 91, 95, 20, 29, 14, 84], ⟨457, true, (7849/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [77, 23, 97, 24, 100, 51, 95], ⟨236, true, (14427/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [40, 34, 94, 95, 93, 19, 61], ⟨679, true, (111021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [78, 9, 36, 96, 78], ⟨126, false, (51017/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [79, 10, 37, 97, 77, 4], ⟨156, false, (570819/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [77, 84, 96, 26, 55, 92, 50], ⟨357, true, (204513/500000)⟩⟩]
def state53 : List Endpoint := [⟨357, true, (204513/500000)⟩, ⟨156, false, (570819/1000000)⟩, ⟨126, false, (51017/125000)⟩, ⟨679, true, (111021/1000000)⟩, ⟨236, true, (14427/125000)⟩, ⟨457, true, (7849/50000)⟩, ⟨145, false, (152723/500000)⟩, ⟨134, false, (172031/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨357, true, (204513/500000)⟩, ⟨156, false, (570819/1000000)⟩, ⟨126, false, (51017/125000)⟩, ⟨679, true, (111021/1000000)⟩, ⟨236, true, (14427/125000)⟩, ⟨457, true, (7849/50000)⟩, ⟨145, false, (152723/500000)⟩, ⟨134, false, (172031/200000)⟩, ⟨13, true, (59437/200000)⟩, ⟨234, true, (144303/1000000)⟩, ⟨156, true, (3781/10000)⟩, ⟨467, false, (152189/500000)⟩, ⟨146, true, (93107/250000)⟩, ⟨347, true, (219313/500000)⟩, ⟨134, true, (347277/500000)⟩, ⟨125, true, (551361/1000000)⟩, ⟨249, true, (552943/1000000)⟩, ⟨247, true, (214883/500000)⟩, ⟨247, false, (17783/31250)⟩, ⟨146, false, (245189/500000)⟩, ⟨245, true, (350993/1000000)⟩, ⟨14, true, (360083/1000000)⟩, ⟨379, true, (136603/1000000)⟩, ⟨269, true, (201983/1000000)⟩, ⟨127, true, (52877/250000)⟩, ⟨469, true, (6449/25000)⟩, ⟨47, true, (165543/1000000)⟩, ⟨467, true, (46607/250000)⟩, ⟨149, true, (31789/200000)⟩, ⟨136, true, (11833/62500)⟩, ⟨157, true, (20529/200000)⟩, ⟨126, true, (145093/500000)⟩, ⟨346, true, (35213/250000)⟩, ⟨137, true, (80543/500000)⟩, ⟨17, true, (5077/50000)⟩, ⟨145, true, (27969/200000)⟩, ⟨123, true, (43123/250000)⟩, ⟨359, true, (40621/100000)⟩, ⟨235, true, (301413/1000000)⟩, ⟨237, true, (81363/500000)⟩, ⟨457, false, (236691/1000000)⟩, ⟨357, false, (145547/250000)⟩, ⟨569, true, (22021/100000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨35, false, (34961/40000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨345, true, (5039/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 30, 31, 32, 33, 36, 37, 39, 40, 41, 42, 43, 45, 51, 56, 60, 61, 62, 66, 74, 76, 77, 78, 79, 80, 81, 83, 85, 87, 88, 89, 90, 91, 92, 93, 96, 97, 98, 99, 103, 105] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [46, 51, 60, 24, 4, 29, 56], ⟨367, true, (113253/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [47, 52, 61, 25, 62, 11, 43], ⟨567, true, (95487/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [9, 14, 31, 34, 9], ⟨346, false, (298399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [10, 15, 32, 35, 40, 58, 56], ⟨569, true, (57153/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [11, 58, 37, 17, 11], ⟨347, false, (606069/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [12, 59, 38, 18, 42, 60, 58], ⟨579, true, (7929/62500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [1, 33, 5, 38, 14, 27, 40], ⟨16, true, (210033/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,5, true⟩, [2, 34, 6, 39, 66, 48], ⟨356, false, (33847/125000)⟩⟩]
def state54 : List Endpoint := [⟨356, false, (33847/125000)⟩, ⟨16, true, (210033/1000000)⟩, ⟨579, true, (7929/62500)⟩, ⟨347, false, (606069/1000000)⟩, ⟨569, true, (57153/250000)⟩, ⟨346, false, (298399/1000000)⟩, ⟨567, true, (95487/500000)⟩, ⟨367, true, (113253/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [3, 35, 7, 40, 51, 48], ⟨456, false, (29089/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [54, 34, 65, 41, 48, 26, 69], ⟨267, true, (7691/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [29, 62, 37, 64, 31, 3], ⟨17, true, (54061/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [30, 63, 38, 65, 31, 58, 72], ⟨257, false, (108693/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [31, 64, 39, 66, 19, 9], ⟨347, false, (590491/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,5, true⟩, [32, 65, 40, 67, 72, 57, 5], ⟨357, false, (56997/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [33, 66, 41, 68, 28, 43], ⟨137, true, (167627/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [16, 67, 13, 45, 53, 51, 19], ⟨237, true, (82407/500000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (82407/500000)⟩, ⟨137, true, (167627/1000000)⟩, ⟨357, false, (56997/100000)⟩, ⟨347, false, (590491/1000000)⟩, ⟨257, false, (108693/250000)⟩, ⟨17, true, (54061/500000)⟩, ⟨267, true, (7691/50000)⟩, ⟨456, false, (29089/125000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [42, 5, 70], ⟨14, true, (73333/200000)⟩⟩, ⟨.polynomial 68, [21, 78, 74], ⟨235, true, (37677/125000)⟩⟩, ⟨.polynomial 0, [80, 49, 30], ⟨124, true, (377807/500000)⟩⟩, ⟨.polynomial 104, [81, 9, 46], ⟨247, true, (13539/31250)⟩⟩, ⟨.polynomial 109, [52, 49, 32], ⟨134, true, (43913/62500)⟩⟩, ⟨.polynomial 110, [53, 20, 48], ⟨347, true, (440533/1000000)⟩⟩, ⟨.polynomial 111, [8, 21, 20], ⟨356, false, (265743/1000000)⟩⟩, ⟨.polynomial 72, [80, 79, 19], ⟨359, true, (103653/250000)⟩⟩]
def state56 : List Endpoint := [⟨359, true, (103653/250000)⟩, ⟨356, false, (265743/1000000)⟩, ⟨347, true, (440533/1000000)⟩, ⟨134, true, (43913/62500)⟩, ⟨247, true, (13539/31250)⟩, ⟨124, true, (377807/500000)⟩, ⟨235, true, (37677/125000)⟩, ⟨14, true, (73333/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 74, [9, 46, 75], ⟨139, true, (39723/100000)⟩⟩, ⟨.polynomial 77, [55, 23, 77], ⟨156, true, (386619/1000000)⟩⟩, ⟨.polynomial 78, [78, 77, 29], ⟨169, true, (297021/1000000)⟩⟩, ⟨.polynomial 7, [91, 85, 35, 9, 77], ⟨123, true, (176331/1000000)⟩⟩, ⟨.polynomial 101, [77, 19, 90, 63, 40], ⟨245, false, (510927/1000000)⟩⟩, ⟨.polynomial 93, [49, 57, 10, 84, 77], ⟨145, true, (147371/1000000)⟩⟩, ⟨.polynomial 102, [13, 82, 23, 84, 49], ⟨17, true, (10937/100000)⟩⟩, ⟨.polynomial 79, [10, 83, 60, 85, 50], ⟨137, true, (33831/200000)⟩⟩]
def state57 : List Endpoint := [⟨137, true, (33831/200000)⟩, ⟨17, true, (10937/100000)⟩, ⟨145, true, (147371/1000000)⟩, ⟨245, false, (510927/1000000)⟩, ⟨123, true, (176331/1000000)⟩, ⟨169, true, (297021/1000000)⟩, ⟨156, true, (386619/1000000)⟩, ⟨139, true, (39723/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨137, true, (33831/200000)⟩, ⟨17, true, (10937/100000)⟩, ⟨145, true, (147371/1000000)⟩, ⟨245, false, (510927/1000000)⟩, ⟨123, true, (176331/1000000)⟩, ⟨169, true, (297021/1000000)⟩, ⟨156, true, (386619/1000000)⟩, ⟨139, true, (39723/100000)⟩, ⟨359, true, (103653/250000)⟩, ⟨356, false, (265743/1000000)⟩, ⟨347, true, (440533/1000000)⟩, ⟨247, true, (13539/31250)⟩, ⟨124, true, (377807/500000)⟩, ⟨235, true, (37677/125000)⟩, ⟨237, true, (82407/500000)⟩, ⟨347, false, (590491/1000000)⟩, ⟨257, false, (108693/250000)⟩, ⟨456, false, (29089/125000)⟩, ⟨579, true, (7929/62500)⟩, ⟨569, true, (57153/250000)⟩, ⟨567, true, (95487/500000)⟩, ⟨367, true, (113253/1000000)⟩, ⟨357, true, (204513/500000)⟩, ⟨126, false, (51017/125000)⟩, ⟨236, true, (14427/125000)⟩, ⟨457, true, (7849/50000)⟩, ⟨145, false, (152723/500000)⟩, ⟨134, false, (172031/200000)⟩, ⟨234, true, (144303/1000000)⟩, ⟨467, false, (152189/500000)⟩, ⟨146, true, (93107/250000)⟩, ⟨125, true, (551361/1000000)⟩, ⟨249, true, (552943/1000000)⟩, ⟨247, false, (17783/31250)⟩, ⟨245, true, (350993/1000000)⟩, ⟨269, true, (201983/1000000)⟩, ⟨127, true, (52877/250000)⟩, ⟨136, true, (11833/62500)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (34961/40000)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨125, false, (104513892803/125000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨35, false, (34961/40000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 19, 20, 23, 26, 28, 30, 31, 32, 34, 36, 37, 38, 39, 41, 43, 44, 47, 48, 50, 52, 55, 56, 61, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 103, [24, 30, 56, 37, 23], ⟨346, true, (148459/1000000)⟩⟩, ⟨.polynomial 15, [57, 7, 56, 31, 18], ⟨126, true, (151671/500000)⟩⟩, ⟨.polynomial 15, [58, 8, 57, 32, 25], ⟨456, true, (1081/6250)⟩⟩, ⟨.polynomial 105, [25, 52, 3, 28, 18], ⟨157, true, (109389/1000000)⟩⟩, ⟨.polynomial 112, [14, 51, 25, 53, 33], ⟨137, true, (42301/250000)⟩⟩, ⟨.polynomial 95, [52, 33, 26, 17, 0, 61, 38], ⟨136, true, (201617/1000000)⟩⟩, ⟨.polynomial 106, [8, 60, 54, 17, 56, 42, 22], ⟨149, true, (1059/6250)⟩⟩, ⟨.polynomial 26, [37, 61, 54, 39, 56, 42, 48], ⟨467, true, (96143/500000)⟩⟩]
def state58 : List Endpoint := [⟨467, true, (96143/500000)⟩, ⟨149, true, (1059/6250)⟩, ⟨136, true, (201617/1000000)⟩, ⟨137, true, (42301/250000)⟩, ⟨157, true, (109389/1000000)⟩, ⟨456, true, (1081/6250)⟩, ⟨126, true, (151671/500000)⟩, ⟨346, true, (148459/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 84, [56, 7, 15, 5, 16, 38, 47], ⟨469, true, (271073/1000000)⟩⟩, ⟨.polynomial 31, [43, 56, 64, 58, 65, 5, 26], ⟨127, true, (221151/1000000)⟩⟩, ⟨.polynomial 37, [38, 57, 22, 31, 14, 2, 37], ⟨267, true, (154509/1000000)⟩⟩, ⟨.polynomial 39, [24, 16, 42, 62, 15, 30, 50], ⟨269, true, (207219/1000000)⟩⟩, ⟨.polynomial 86, [25, 58, 65, 66, 16, 30, 54], ⟨379, true, (68737/500000)⟩⟩, ⟨.polynomial 41, [47, 59, 15, 67, 25, 31, 55], ⟨479, true, (85041/500000)⟩⟩, ⟨.polynomial 97, [71, 15, 10], ⟨15, true, (311759/1000000)⟩⟩, ⟨.polynomial 113, [49, 59, 41], ⟨125, false, (828017/1000000)⟩⟩]
def state59 : List Endpoint := [⟨125, false, (828017/1000000)⟩, ⟨15, true, (311759/1000000)⟩, ⟨479, true, (85041/500000)⟩, ⟨379, true, (68737/500000)⟩, ⟨269, true, (207219/1000000)⟩, ⟨267, true, (154509/1000000)⟩, ⟨127, true, (221151/1000000)⟩, ⟨469, true, (271073/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 46, [72, 71, 13], ⟨245, true, (4487/12500)⟩⟩, ⟨.polynomial 88, [73, 15, 47], ⟨124, true, (76877/100000)⟩⟩, ⟨.polynomial 88, [62, 74, 16], ⟨146, false, (238611/500000)⟩⟩, ⟨.polynomial 47, [63, 9, 68], ⟨247, false, (559413/1000000)⟩⟩, ⟨.polynomial 98, [76, 9, 12], ⟨247, true, (87959/200000)⟩⟩, ⟨.polynomial 48, [77, 9, 12], ⟨249, true, (142823/250000)⟩⟩, ⟨.polynomial 108, [21, 16, 52], ⟨134, true, (90313/125000)⟩⟩, ⟨.polynomial 52, [22, 44, 15], ⟨347, true, (226999/500000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (226999/500000)⟩, ⟨134, true, (90313/125000)⟩, ⟨249, true, (142823/250000)⟩, ⟨247, true, (87959/200000)⟩, ⟨247, false, (559413/1000000)⟩, ⟨146, false, (238611/500000)⟩, ⟨124, true, (76877/100000)⟩, ⟨245, true, (4487/12500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨347, true, (226999/500000)⟩, ⟨134, true, (90313/125000)⟩, ⟨249, true, (142823/250000)⟩, ⟨247, true, (87959/200000)⟩, ⟨247, false, (559413/1000000)⟩, ⟨146, false, (238611/500000)⟩, ⟨124, true, (76877/100000)⟩, ⟨245, true, (4487/12500)⟩, ⟨125, false, (828017/1000000)⟩, ⟨15, true, (311759/1000000)⟩, ⟨479, true, (85041/500000)⟩, ⟨379, true, (68737/500000)⟩, ⟨127, true, (221151/1000000)⟩, ⟨469, true, (271073/1000000)⟩, ⟨467, true, (96143/500000)⟩, ⟨149, true, (1059/6250)⟩, ⟨136, true, (201617/1000000)⟩, ⟨137, true, (42301/250000)⟩, ⟨157, true, (109389/1000000)⟩, ⟨456, true, (1081/6250)⟩, ⟨126, true, (151671/500000)⟩, ⟨346, true, (148459/1000000)⟩, ⟨145, true, (147371/1000000)⟩, ⟨245, false, (510927/1000000)⟩, ⟨123, true, (176331/1000000)⟩, ⟨359, true, (103653/250000)⟩, ⟨356, false, (265743/1000000)⟩, ⟨235, true, (37677/125000)⟩, ⟨237, true, (82407/500000)⟩, ⟨579, true, (7929/62500)⟩, ⟨569, true, (57153/250000)⟩, ⟨567, true, (95487/500000)⟩, ⟨236, true, (14427/125000)⟩, ⟨345, false, (153/500)⟩, ⟨349, false, (202669604439/250000000000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨35, false, (34961/40000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 32, 33, 37, 38, 42, 43, 44, 48, 62, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 54, [42, 14, 40], ⟨146, true, (189143/500000)⟩⟩, ⟨.polynomial 56, [19, 32, 41], ⟨156, true, (393363/1000000)⟩⟩, ⟨.polynomial 99, [29, 25], ⟨234, true, (37719/250000)⟩⟩, ⟨.polynomial 90, [10, 7], ⟨457, true, (162667/1000000)⟩⟩, ⟨.polynomial 114, [23, 30], ⟨345, true, (12803/100000)⟩⟩, ⟨.polynomial 60, [14], ⟨13, true, (311759/1000000)⟩⟩, ⟨.polynomial 61, [28], ⟨134, false, (852629/1000000)⟩⟩, ⟨.polynomial 61, [8], ⟨145, false, (34687/125000)⟩⟩]
def state61 : List Endpoint := [⟨145, false, (34687/125000)⟩, ⟨134, false, (852629/1000000)⟩, ⟨13, true, (311759/1000000)⟩, ⟨345, true, (12803/100000)⟩, ⟨457, true, (162667/1000000)⟩, ⟨234, true, (37719/250000)⟩, ⟨156, true, (393363/1000000)⟩, ⟨146, true, (189143/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 62, [3], ⟨135, false, (87197/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 7,9, true⟩, [32, 28, 57, 58, 56, 19, 38], ⟨679, true, (56597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [47, 9, 30, 59, 47], ⟨126, false, (201139/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, true⟩, [48, 10, 31, 60, 19, 3], ⟨156, false, (5487/10000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,5, false⟩, [47, 51, 59, 24, 39, 58, 37], ⟨357, true, (25893/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [48, 52, 60, 25, 45, 29, 57], ⟨367, true, (115349/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [49, 53, 61, 26, 62, 12, 44], ⟨567, true, (39847/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [8, 14, 31, 36, 8], ⟨346, false, (136363/500000)⟩⟩]
def state62 : List Endpoint := [⟨346, false, (136363/500000)⟩, ⟨567, true, (39847/200000)⟩, ⟨367, true, (115349/1000000)⟩, ⟨357, true, (25893/62500)⟩, ⟨156, false, (5487/10000)⟩, ⟨126, false, (201139/500000)⟩, ⟨679, true, (56597/500000)⟩, ⟨135, false, (87197/100000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [9, 15, 32, 37, 41, 59, 57], ⟨569, true, (235689/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [10, 59, 34, 17, 10], ⟨347, false, (23617/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [11, 60, 35, 18, 51, 10], ⟨457, false, (230097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [12, 61, 36, 19, 44, 62, 60], ⟨579, true, (128079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [2, 34, 6, 41, 44, 26, 32], ⟨126, true, (303343/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [3, 35, 7, 42, 54, 2], ⟨456, false, (227133/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,7, true⟩, [56, 35, 66, 43, 50, 25, 69], ⟨267, true, (39199/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,5, true⟩, [28, 63, 37, 65, 30, 31, 71], ⟨257, false, (6519/15625)⟩⟩]
def state63 : List Endpoint := [⟨257, false, (6519/15625)⟩, ⟨267, true, (39199/250000)⟩, ⟨456, false, (227133/1000000)⟩, ⟨126, true, (303343/1000000)⟩, ⟨579, true, (128079/1000000)⟩, ⟨457, false, (230097/1000000)⟩, ⟨347, false, (23617/40000)⟩, ⟨569, true, (235689/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [29, 64, 38, 66, 73, 13], ⟨267, false, (45473/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, true⟩, [30, 65, 39, 67, 18, 9], ⟨347, false, (573461/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [31, 66, 40, 68, 27, 42], ⟨137, true, (18009/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 2,3, false⟩, [15, 67, 12, 45, 54, 51, 59], ⟨237, true, (169059/1000000)⟩⟩, ⟨.polynomial 0, [77, 7, 27], ⟨124, true, (774629/1000000)⟩⟩, ⟨.polynomial 0, [66, 78, 8], ⟨146, false, (477221/1000000)⟩⟩, ⟨.polynomial 104, [79, 7, 44], ⟨247, true, (221041/500000)⟩⟩, ⟨.polynomial 109, [52, 47, 30], ⟨134, true, (364181/500000)⟩⟩]
def state64 : List Endpoint := [⟨134, true, (364181/500000)⟩, ⟨247, true, (221041/500000)⟩, ⟨146, false, (477221/1000000)⟩, ⟨124, true, (774629/1000000)⟩, ⟨237, true, (169059/1000000)⟩, ⟨137, true, (18009/100000)⟩, ⟨347, false, (573461/1000000)⟩, ⟨267, false, (45473/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 110, [53, 18, 46], ⟨347, true, (228047/500000)⟩⟩, ⟨.polynomial 110, [7, 19, 47], ⟨346, false, (132913/500000)⟩⟩, ⟨.polynomial 115, [21, 7, 52], ⟨135, true, (703767/1000000)⟩⟩, ⟨.polynomial 72, [80, 79, 18], ⟨359, true, (421689/1000000)⟩⟩, ⟨.polynomial 74, [9, 47, 75], ⟨139, true, (102641/250000)⟩⟩, ⟨.polynomial 116, [7, 79, 77], ⟨467, false, (291221/1000000)⟩⟩, ⟨.polynomial 77, [56, 23, 78], ⟨156, true, (50203/125000)⟩⟩, ⟨.polynomial 78, [79, 78, 29], ⟨169, true, (149597/500000)⟩⟩]
def state65 : List Endpoint := [⟨169, true, (149597/500000)⟩, ⟨156, true, (50203/125000)⟩, ⟨467, false, (291221/1000000)⟩, ⟨139, true, (102641/250000)⟩, ⟨359, true, (421689/1000000)⟩, ⟨135, true, (703767/1000000)⟩, ⟨346, false, (132913/500000)⟩, ⟨347, true, (228047/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨169, true, (149597/500000)⟩, ⟨156, true, (50203/125000)⟩, ⟨467, false, (291221/1000000)⟩, ⟨139, true, (102641/250000)⟩, ⟨359, true, (421689/1000000)⟩, ⟨135, true, (703767/1000000)⟩, ⟨346, false, (132913/500000)⟩, ⟨347, true, (228047/500000)⟩, ⟨134, true, (364181/500000)⟩, ⟨247, true, (221041/500000)⟩, ⟨124, true, (774629/1000000)⟩, ⟨237, true, (169059/1000000)⟩, ⟨347, false, (573461/1000000)⟩, ⟨267, false, (45473/200000)⟩, ⟨257, false, (6519/15625)⟩, ⟨456, false, (227133/1000000)⟩, ⟨579, true, (128079/1000000)⟩, ⟨569, true, (235689/1000000)⟩, ⟨567, true, (39847/200000)⟩, ⟨367, true, (115349/1000000)⟩, ⟨357, true, (25893/62500)⟩, ⟨126, false, (201139/500000)⟩, ⟨135, false, (87197/100000)⟩, ⟨145, false, (34687/125000)⟩, ⟨134, false, (852629/1000000)⟩, ⟨13, true, (311759/1000000)⟩, ⟨457, true, (162667/1000000)⟩, ⟨234, true, (37719/250000)⟩, ⟨146, true, (189143/500000)⟩, ⟨249, true, (142823/250000)⟩, ⟨247, false, (559413/1000000)⟩, ⟨245, true, (4487/12500)⟩, ⟨127, true, (221151/1000000)⟩, ⟨149, true, (1059/6250)⟩, ⟨136, true, (201617/1000000)⟩, ⟨145, true, (147371/1000000)⟩, ⟨235, true, (37677/125000)⟩, ⟨236, true, (14427/125000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨249, false, (21384777959/25000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨35, false, (34961/40000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 18, 20, 23, 25, 26, 27, 29, 31, 32, 33, 34, 36, 37, 39, 42, 44, 47, 52, 55, 56, 62, 67, 72, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 7, [52, 5, 25, 36, 41], ⟨123, true, (45599/250000)⟩⟩, ⟨.polynomial 101, [41, 16, 52, 36, 29], ⟨245, false, (488281/1000000)⟩⟩, ⟨.polynomial 93, [33, 35, 12, 48, 41], ⟨145, true, (155323/1000000)⟩⟩, ⟨.polynomial 103, [40, 31, 54, 37, 24], ⟨346, true, (155143/1000000)⟩⟩, ⟨.polynomial 103, [25, 10, 55, 38, 32], ⟨236, false, (233119/1000000)⟩⟩, ⟨.polynomial 15, [56, 6, 55, 33, 20], ⟨126, true, (63867/200000)⟩⟩, ⟨.polynomial 15, [57, 7, 56, 34, 27], ⟨456, true, (90151/500000)⟩⟩, ⟨.polynomial 117, [18, 23, 56, 27, 21], ⟨379, true, (28849/200000)⟩⟩]
def state66 : List Endpoint := [⟨379, true, (28849/200000)⟩, ⟨456, true, (90151/500000)⟩, ⟨126, true, (63867/200000)⟩, ⟨236, false, (233119/1000000)⟩, ⟨346, true, (155143/1000000)⟩, ⟨145, true, (155323/1000000)⟩, ⟨245, false, (488281/1000000)⟩, ⟨123, true, (45599/250000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 118, [19, 51, 40, 27, 21], ⟨137, true, (181347/1000000)⟩⟩, ⟨.polynomial 105, [29, 54, 0, 35, 21], ⟨157, true, (59313/500000)⟩⟩, ⟨.polynomial 112, [17, 53, 29, 55, 12], ⟨137, true, (182487/1000000)⟩⟩, ⟨.polynomial 95, [54, 38, 30, 21, 0, 62, 41], ⟨136, true, (43029/200000)⟩⟩, ⟨.polynomial 119, [17, 63, 20, 62, 35, 7, 33], ⟨345, true, (42569/250000)⟩⟩, ⟨.polynomial 82, [57, 50, 16, 63, 17, 7, 35], ⟨269, true, (21053/100000)⟩⟩, ⟨.polynomial 106, [11, 63, 58, 23, 60, 46, 28], ⟨149, true, (182461/1000000)⟩⟩, ⟨.polynomial 26, [43, 64, 58, 44, 60, 1, 53], ⟨467, true, (197873/1000000)⟩⟩]
def state67 : List Endpoint := [⟨467, true, (197873/1000000)⟩, ⟨149, true, (182461/1000000)⟩, ⟨269, true, (21053/100000)⟩, ⟨345, true, (42569/250000)⟩, ⟨136, true, (43029/200000)⟩, ⟨137, true, (182487/1000000)⟩, ⟨157, true, (59313/500000)⟩, ⟨137, true, (181347/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 31, [47, 59, 66, 61, 67, 6, 31], ⟨127, true, (233627/1000000)⟩⟩, ⟨.polynomial 37, [44, 60, 27, 36, 16, 1, 41], ⟨267, true, (81791/500000)⟩⟩, ⟨.polynomial 46, [69, 68, 11], ⟨245, true, (183151/500000)⟩⟩, ⟨.polynomial 88, [70, 13, 47], ⟨124, true, (790621/1000000)⟩⟩, ⟨.polynomial 88, [60, 71, 14], ⟨146, false, (461229/1000000)⟩⟩, ⟨.polynomial 47, [61, 4, 66], ⟨247, false, (546937/1000000)⟩⟩, ⟨.polynomial 98, [73, 4, 6], ⟨247, true, (90891/200000)⟩⟩, ⟨.polynomial 49, [6, 72, 65], ⟨129, true, (419627/1000000)⟩⟩]
def state68 : List Endpoint := [⟨129, true, (419627/1000000)⟩, ⟨247, true, (90891/200000)⟩, ⟨247, false, (546937/1000000)⟩, ⟨146, false, (461229/1000000)⟩, ⟨124, true, (790621/1000000)⟩, ⟨245, true, (183151/500000)⟩, ⟨267, true, (81791/500000)⟩, ⟨127, true, (233627/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨129, true, (419627/1000000)⟩, ⟨247, true, (90891/200000)⟩, ⟨247, false, (546937/1000000)⟩, ⟨146, false, (461229/1000000)⟩, ⟨124, true, (790621/1000000)⟩, ⟨245, true, (183151/500000)⟩, ⟨127, true, (233627/1000000)⟩, ⟨467, true, (197873/1000000)⟩, ⟨149, true, (182461/1000000)⟩, ⟨345, true, (42569/250000)⟩, ⟨136, true, (43029/200000)⟩, ⟨137, true, (182487/1000000)⟩, ⟨157, true, (59313/500000)⟩, ⟨379, true, (28849/200000)⟩, ⟨126, true, (63867/200000)⟩, ⟨346, true, (155143/1000000)⟩, ⟨145, true, (155323/1000000)⟩, ⟨245, false, (488281/1000000)⟩, ⟨123, true, (45599/250000)⟩, ⟨169, true, (149597/500000)⟩, ⟨359, true, (421689/1000000)⟩, ⟨569, true, (235689/1000000)⟩, ⟨567, true, (39847/200000)⟩, ⟨367, true, (115349/1000000)⟩, ⟨357, true, (25893/62500)⟩, ⟨146, true, (189143/500000)⟩, ⟨235, true, (37677/125000)⟩, ⟨236, true, (14427/125000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23, 24, 28, 41, 42, 43, 44, 52, 60, 61, 62, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 108, [15, 10, 25], ⟨134, true, (374287/500000)⟩⟩, ⟨.polynomial 52, [16, 24, 8], ⟨347, true, (93673/200000)⟩⟩, ⟨.polynomial 120, [26, 13, 14], ⟨135, true, (715401/1000000)⟩⟩, ⟨.polynomial 54, [35, 10, 33], ⟨146, true, (383873/1000000)⟩⟩, ⟨.polynomial 56, [16, 26, 34], ⟨156, true, (410861/1000000)⟩⟩, ⟨.polynomial 99, [31, 22], ⟨234, true, (157549/1000000)⟩⟩, ⟨.polynomial 90, [11, 8], ⟨457, true, (85231/500000)⟩⟩, ⟨.polynomial 61, [23], ⟨134, false, (844677/1000000)⟩⟩]
def state69 : List Endpoint := [⟨134, false, (844677/1000000)⟩, ⟨457, true, (85231/500000)⟩, ⟨234, true, (157549/1000000)⟩, ⟨156, true, (410861/1000000)⟩, ⟨146, true, (383873/1000000)⟩, ⟨135, true, (715401/1000000)⟩, ⟨347, true, (93673/200000)⟩, ⟨134, true, (374287/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 61, [7], ⟨145, false, (125713/500000)⟩⟩, ⟨.polynomial 62, [18], ⟨135, false, (207431/250000)⟩⟩, ⟨.polynomial 62, [7], ⟨345, false, (284599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [40, 7, 25, 49, 40], ⟨126, false, (396691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,9, true⟩, [41, 44, 18, 13, 12, 20], ⟨179, true, (93471/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 3,6, false⟩, [41, 0, 49, 19, 40, 23, 47], ⟨367, true, (29419/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 7, 5,6, true⟩, [42, 1, 50, 20, 51, 9, 35], ⟨567, true, (104177/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [7, 11, 25, 30, 35, 48, 46], ⟨569, true, (30297/125000)⟩⟩]
def state70 : List Endpoint := [⟨569, true, (30297/125000)⟩, ⟨567, true, (104177/500000)⟩, ⟨367, true, (29419/250000)⟩, ⟨179, true, (93471/1000000)⟩, ⟨126, false, (396691/1000000)⟩, ⟨345, false, (284599/1000000)⟩, ⟨135, false, (207431/250000)⟩, ⟨145, false, (125713/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [8, 48, 27, 14, 8], ⟨347, false, (56919/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [9, 49, 28, 15, 6, 8], ⟨457, false, (2559/12500)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [1, 25, 4, 33, 36, 22, 24], ⟨126, true, (161053/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 4,5, true⟩, [2, 26, 5, 34, 8, 1], ⟨456, false, (50997/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [23, 50, 27, 52, 19, 30], ⟨137, true, (194319/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,5, true⟩, [24, 51, 28, 53, 12, 1], ⟨457, false, (38233/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,9, true⟩, [25, 52, 29, 54, 30, 41], ⟨179, true, (48559/500000)⟩⟩, ⟨.polynomial 0, [61, 4, 19], ⟨124, true, (798979/1000000)⟩⟩]
def state71 : List Endpoint := [⟨124, true, (798979/1000000)⟩, ⟨179, true, (48559/500000)⟩, ⟨457, false, (38233/200000)⟩, ⟨137, true, (194319/1000000)⟩, ⟨456, false, (50997/250000)⟩, ⟨126, true, (161053/500000)⟩, ⟨457, false, (2559/12500)⟩, ⟨347, false, (56919/100000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨124, true, (798979/1000000)⟩, ⟨179, true, (48559/500000)⟩, ⟨457, false, (38233/200000)⟩, ⟨137, true, (194319/1000000)⟩, ⟨456, false, (50997/250000)⟩, ⟨569, true, (30297/125000)⟩, ⟨567, true, (104177/500000)⟩, ⟨126, false, (396691/1000000)⟩, ⟨135, false, (207431/250000)⟩, ⟨457, true, (85231/500000)⟩, ⟨234, true, (157549/1000000)⟩, ⟨146, true, (383873/1000000)⟩, ⟨247, false, (546937/1000000)⟩, ⟨245, true, (183151/500000)⟩, ⟨157, true, (59313/500000)⟩, ⟨379, true, (28849/200000)⟩, ⟨236, true, (14427/125000)⟩, ⟨129, false, (272624209427/500000000000)⟩, ⟨124, false, (218391/250000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 8, 9, 12, 14, 17, 18, 20, 26, 29, 36, 37, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 72, [23, 22, 5], ⟨359, true, (53547/125000)⟩⟩, ⟨.polynomial 74, [4, 16, 2], ⟨139, true, (217841/500000)⟩⟩, ⟨.polynomial 77, [16, 8, 21], ⟨156, true, (20999/50000)⟩⟩, ⟨.polynomial 121, [15, 7, 29, 12, 16], ⟨467, false, (261303/1000000)⟩⟩, ⟨.polynomial 15, [30, 1, 29, 15, 8], ⟨126, true, (366483/1000000)⟩⟩, ⟨.polynomial 15, [31, 2, 30, 16, 12], ⟨456, true, (94227/500000)⟩⟩, ⟨.polynomial 122, [15, 25, 27, 12, 2], ⟨157, true, (134823/1000000)⟩⟩, ⟨.polynomial 80, [27, 17, 5, 20, 6, 7, 15], ⟨249, true, (77813/125000)⟩⟩]
def state72 : List Endpoint := [⟨249, true, (77813/125000)⟩, ⟨157, true, (134823/1000000)⟩, ⟨456, true, (94227/500000)⟩, ⟨126, true, (366483/1000000)⟩, ⟨467, false, (261303/1000000)⟩, ⟨156, true, (20999/50000)⟩, ⟨139, true, (217841/500000)⟩, ⟨359, true, (53547/125000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 82, [28, 24, 6, 33, 7, 3, 16], ⟨269, true, (12549/50000)⟩⟩, ⟨.polynomial 26, [20, 33, 28, 1, 30, 0, 26], ⟨467, true, (10723/50000)⟩⟩, ⟨.polynomial 31, [23, 29, 35, 31, 36, 3, 14], ⟨127, true, (270867/1000000)⟩⟩, ⟨.polynomial 88, [29, 37, 6], ⟨146, false, (414081/1000000)⟩⟩, ⟨.polynomial 47, [30, 1, 33], ⟨247, false, (509697/1000000)⟩⟩, ⟨.polynomial 123, [7, 1, 10], ⟨145, true, (194353/1000000)⟩⟩, ⟨.polynomial 54, [35, 4, 33], ⟨146, true, (20023/50000)⟩⟩, ⟨.polynomial 90, [17, 2], ⟨245, false, (95247/250000)⟩⟩]
def state73 : List Endpoint := [⟨245, false, (95247/250000)⟩, ⟨146, true, (20023/50000)⟩, ⟨145, true, (194353/1000000)⟩, ⟨247, false, (509697/1000000)⟩, ⟨146, false, (414081/1000000)⟩, ⟨127, true, (270867/1000000)⟩, ⟨467, true, (10723/50000)⟩, ⟨269, true, (12549/50000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨245, false, (95247/250000)⟩, ⟨146, true, (20023/50000)⟩, ⟨145, true, (194353/1000000)⟩, ⟨456, true, (94227/500000)⟩, ⟨124, false, (218391/250000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 10, 34, 41, 42] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [0, 3, 5, 6, 4, 2], ⟨146, false, (79929/200000)⟩⟩]
def state74 : List Endpoint := [⟨146, false, (79929/200000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmpmmppmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS hCFP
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 2) (u := 0) (low := (20023/50000)) (high := (79929/200000))
    hstate74 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds false (Bracket.eval W (2,7,9)))
    (hCFP : OrientHolds true (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRppmpmmppmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hAQS hBEP hBFP hBQS hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmpmmppmmp
